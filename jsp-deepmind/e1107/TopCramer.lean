import CofactorDescent
import Mathlib.LinearAlgebra.Matrix.Adjugate
/-! BC：低次线性组合的 Cramer 次数界与其余叉积。 -/
noncomputable section
namespace Erdos1107.Top
open Finset Matrix MvPolynomial
variable {σ K I : Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "P" => MvPolynomial σ K

theorem cramer_bound (M : Matrix I I P) (u : I → P) (d e : ℕ)
    (hm : ∀ i j, (M i j).totalDegree ≤ d)
    (hu : ∀ i, (u i).totalDegree ≤ e) (j : I) :
    (M.cramer u j).totalDegree ≤ e + (Fintype.card I-1)*d := by
  rw [cramer_apply,det_apply']
  refine totalDegree_finsetSum_le fun π _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  have hc (z : ℤ) : (z : P).totalDegree = 0 := by
    rw [← map_intCast (C : K →+* P),totalDegree_C]
  rw [hc,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [← add_sum_erase _ _ (mem_univ j),updateCol_self]
  refine Nat.add_le_add (hu _) ?_
  calc
    _ ≤ ∑ _i ∈ univ.erase j, d := sum_le_sum fun i hi => by
      rw [updateCol_ne (mem_erase.mp hi).1]
      exact hm _ _
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul]

theorem cross_extend {T : Type*} (A J : T → P) (i₀ : T) {D : ℕ}
    (hd : 0 < D) (he : (A i₀).totalDegree = D) (ha : ∀ i, (A i).totalDegree ≤ D)
    (hx : ∀ i, (A i * J i₀ - A i₀ * J i).totalDegree < D) :
    ∀ i j, (A i * J j - A j * J i).totalDegree < D := by
  intro i j
  have hz : A i₀ ≠ 0 := by intro h; rw [h,totalDegree_zero] at he; omega
  by_cases h : A i * J j - A j * J i = 0
  · rw [h,totalDegree_zero]; exact hd
  have e : A i₀*(A i * J j - A j * J i) =
      A j*(A i * J i₀ - A i₀ * J i)-A i*(A j * J i₀ - A i₀ * J j) := by ring
  have hu : (A i₀*(A i * J j - A j * J i)).totalDegree < D+D := by
    rw [e]
    apply lt_of_le_of_lt (totalDegree_sub _ _)
    exact max_lt ((totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_le_of_lt (ha j) (hx i)))
      ((totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_le_of_lt (ha i) (hx j)))
  rw [totalDegree_mul_of_isDomain hz h,he] at hu
  exact Nat.lt_of_add_lt_add_left hu

def cof (M : Matrix I I P) (b : I → P) (i : Option I) : P :=
  i.elim M.det (fun j => -(M.cramer b j))
def mix (M : Matrix I I P) (b : I → P) (A : Option I → P) : I → P :=
  A none • b + M *ᵥ (fun i => A (some i))

theorem cramer_mix (M : Matrix I I P) (b : I → P) (A : Option I → P) (j : I) :
    A (some j)*cof M b none - A none*cof M b (some j) = M.cramer (mix M b A) j := by
  have h (v : I → P) : M.cramer (M *ᵥ v) = M.det • v := by
    rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [mix,map_add,map_smul,h,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change A (some j)*M.det - A none * -(M.cramer b j) = _
  ring

theorem cofactor_mix_zero (M : Matrix I I P) (b : I → P) :
    mix M b (cof M b) = 0 := by
  change M.det • b + M *ᵥ -(M.cramer b) = 0
  rw [mulVec_neg,mulVec_cramer,add_neg_cancel]

omit [DecidableEq I] in
theorem mix_apply (M : Matrix I I P) (b : I → P) (A : Option I → P) (i : I) :
    mix M b A i = ∑ j, A j * j.elim (b i) (M i) := by
  rw [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_option]
  change A none*b i + (∑ j, M i j*A (some j)) = A none*b i + ∑ j, A (some j)*M i j
  exact congrArg (_+·) (sum_congr rfl fun _ _ => mul_comm _ _)

#print axioms cramer_bound
#print axioms cross_extend
#print axioms cramer_mix
#print axioms cofactor_mix_zero
#print axioms mix_apply

/-- 每个极大子式都为零。用 none 标出梯度乘子中次数最大的一个。 -/
theorem vanish (M : Matrix I I P) (b : I → P) (A : Option I → P)
    {D d e : ℕ} (hc : e + (Fintype.card I-1)*d < D)
    (hD : (A none).totalDegree = D) (ha : ∀ i, (A i).totalDegree ≤ D)
    (hp : primitive (fun i => homogeneousComponent D (A i)))
    (hm : ∀ i j, (M i j).totalDegree ≤ d)
    (hu : ∀ i, (mix M b A i).totalDegree ≤ e)
    (hn : ∃ i, mix M b A i ≠ 0) : M.det = 0 ∧ ∀ j, M.cramer b j = 0 := by
  obtain ⟨i,hi⟩ := hn
  have hd : 0 < D := (Nat.zero_le _).trans_lt hc
  have hx (j : Option I) : (A j * cof M b none - A none * cof M b j).totalDegree < D := by
    cases j with
    | none => simpa using hd
    | some k =>
      rw [cramer_mix]
      exact (cramer_bound M _ d e hm hu k).trans_lt hc
  have he := cross_extend A (cof M b) none hd hD ha hx
  have hz := cofactor_zero A (cof M b) (fun j => j.elim (b i) (M i)) hd ha hp he
    (by rw [← mix_apply,cofactor_mix_zero]; rfl) (by rw [← mix_apply]; exact hi)
  refine ⟨hz none,fun j => ?_⟩
  exact neg_eq_zero.mp (hz (some j))

#print axioms vanish
end Erdos1107.Top
