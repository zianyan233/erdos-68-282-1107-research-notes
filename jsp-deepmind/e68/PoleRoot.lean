import PoleSign
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic

/-! 尾差的有理矩阵刻画；可计算根有严格方向和既约分母下界。 -/
namespace E68.Poles
open Polynomial Finset
noncomputable section
variable {s : Finset ℕ}

def head (s : Finset ℕ) : ℚ := ∑ i ∈ s, (d i)⁻¹
def form (s : Finset ℕ) (t : ℕ) (f g : ℚ[X]) : ℚ :=
  ∑ i ∈ s, (d i)⁻¹ * L i (X^t * f * g)
def point (s : Finset ℕ) (t : ℕ) : ℚ := head s - (eval 1 (dual s t))⁻¹

/-- 秩一扰动矩阵的归一化核；不用行列式记号。 -/
def Root (s : Finset ℕ) (t : ℕ) (z : ℚ) : Prop :=
  ∃ f : ℚ[X], f.natDegree < dim s ∧ eval 1 f ≠ 0 ∧
    ∀ g : ℚ[X], g.natDegree < dim s →
      form s t f g + (z-head s)*eval 1 f*eval 1 g = 0

theorem entries (hs : good s) (t b c : ℕ) :
    form s t (X^b) (X^c) = ∑ i ∈ s, (d i)⁻¹ * a i ^ ((t+b+c)/i) := by
  unfold form
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_add, ← pow_add, LX (hs i hi)]

theorem symmetric (s : Finset ℕ) (t : ℕ) (f g : ℚ[X]) :
    form s t f g = form s t g f := by
  unfold form
  simp_rw [mul_right_comm (X^t : ℚ[X]) f g]

theorem phiDual (hs : good s) {i : ℕ} (hi : i ∈ s) (t : ℕ) (f : ℚ[X]) :
    phi i (X^t * f * dual s t) =
      phi i (C (d i * eval 1 (P s i)) * (U s i * f)) := by
  rw [map_mul (phi i) _ (dual s t), dual, phiGlue hi]
  have hu := invP hs hi
  have hw := invW (hs i hi) t
  calc
    _ = (phi i (C (d i * eval 1 (P s i))) * (phi i (U s i) * phi i f)) *
        (phi i (U s i) * phi i (P s i)) * (phi i (W i t) * phi i (X^t)) := by simp only [map_mul, map_pow]; ring
    _ = _ := by rw [hu, hw, mul_one, mul_one]; simp only [map_mul]

theorem reproduce (hs : good s) (t : ℕ) {f : ℚ[X]} (hf : f.natDegree < dim s) :
    form s t f (dual s t) = eval 1 f := by
  have he := congrArg (eval (1:ℚ)) (interp hs hf)
  rw [glue, eval_finsetSum] at he
  rw [he, form]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := redEq (hs i hi) (phiDual hs hi t f)
  rw [L, hh, redC (hs i hi), eval_mul, eval_C, eval_mul]
  have hn := (dp (hs i hi)).ne'
  field_simp

theorem dualPos {l : ℕ} (hs : good s) (hl : l ∈ s) (hm : ∀ i ∈ s, i ≤ l) (t : ℕ) :
    0 < eval 1 (dual s t) := by
  have h := Finset.prod_pos (s:=s.erase l) (f:=d)
    (fun i h => dp (hs _ (mem_erase.mp h).2))
  exact (mul_pos (dp (hs l hl)) (pow_pos h 2)).trans_le (dualLower hs hl hm t)

theorem rootIff {l : ℕ} (hs : good s) (hl : l ∈ s) (hm : ∀ i ∈ s, i ≤ l) (t : ℕ) (z : ℚ) :
    Root s t z ↔ z = point s t := by
  have hR := (dualPos hs hl hm t).ne'
  have hD := dualDim hs ⟨l,hl⟩ t
  constructor
  · rintro ⟨f,hf,he,hg⟩
    have h := hg _ hD
    rw [reproduce hs t hf] at h
    have h1 : 1 + (z-head s) * eval 1 (dual s t) = 0 := by
      apply (mul_eq_zero.mp (show eval 1 f * (1+(z-head s)*eval 1 (dual s t)) = 0 by
        linear_combination h)).resolve_left he
    unfold point
    field_simp
    linear_combination h1
  · rintro rfl
    refine ⟨dual s t,hD,hR,?_⟩
    intro g hg
    rw [symmetric, reproduce hs t hg, point, sub_right_comm, sub_self, zero_sub,
      neg_mul, inv_mul_cancel₀ hR]
    ring

theorem pointGap {l : ℕ} (hs : good s) (hl : l ∈ s) (hm : ∀ i ∈ s, i ≤ l) (t : ℕ) :
    0 < head s - point s t ∧
    head s - point s t ≤ (d l * (∏ i ∈ s.erase l, d i)^2)⁻¹ := by
  rw [point, sub_sub_cancel]
  have hp := Finset.prod_pos (s:=s.erase l) (f:=d)
    (fun i h => dp (hs _ (mem_erase.mp h).2))
  exact ⟨inv_pos.mpr (dualPos hs hl hm t),
    (inv_le_inv₀ (dualPos hs hl hm t) (mul_pos (dp (hs l hl)) (pow_pos hp _))).mpr
      (dualLower hs hl hm t)⟩

theorem headDen (hs : good s) : ((head s).den : ℚ) ≤ ∏ i ∈ s, d i := by
  induction s using Finset.induction_on with
  | empty => simp [head]
  | @insert i s hi ih =>
    have hh := hs i (mem_insert_self _ _)
    have hz : 0 < i.factorial-1 := by have := Nat.self_le_factorial i; omega
    have he : ((d i)⁻¹).den = i.factorial-1 := by
      have hd : d i = ((i.factorial-1:ℕ):ℚ) := by
        rw [Nat.cast_sub (Nat.factorial_pos _), Nat.cast_one]
        rfl
      rw [hd, Rat.den_inv]
      rw [Rat.num_natCast]
      split
      · omega
      · simp
    rw [head, sum_insert hi, prod_insert hi]
    have hb := Rat.add_den_dvd (d i)⁻¹ (head s)
    have hn := Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) hb
    apply le_trans (Nat.cast_le (α:=ℚ) |>.mpr hn)
    rw [Nat.cast_mul, he, Nat.cast_sub (Nat.factorial_pos _), Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (ih (fun j h => hs _ (mem_insert_of_mem h))) (dp hh).le

theorem ratSeparation {x y : ℚ} (h : 0 < x-y) :
    (x-y)⁻¹ ≤ (x.den : ℚ) * (y.den : ℚ) := by
  let r := x-y
  have h1 : 1 ≤ r.num := Rat.num_pos.mpr h
  have hr : 0 < (r.den:ℚ) := by exact_mod_cast Rat.den_pos r
  have hx := (div_eq_iff hr.ne').mp (Rat.num_div_den r)
  have hl : r⁻¹ ≤ (r.den : ℚ) := by
    apply (inv_le_iff_one_le_mul₀' h).mpr
    change 1 ≤ r * r.den
    rw [← hx]
    exact_mod_cast h1
  have hd := Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.sub_den_dvd x y)
  exact hl.trans (by exact_mod_cast hd)

theorem pointDen {l : ℕ} (hs : good s) (hl : l ∈ s) (hm : ∀ i ∈ s, i ≤ l) (t : ℕ) :
    (∏ i ∈ s.erase l, d i) ≤ ((point s t).den:ℚ) := by
  have hh := headDen hs
  rw [← Finset.mul_prod_erase s d hl] at hh
  have hp := Finset.prod_pos (s:=s.erase l) (f:=d)
    (fun i h => dp (hs _ (mem_erase.mp h).2))
  have hm' := ratSeparation (pointGap hs hl hm t).1
  have h2 := hm'.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  rw [point, sub_sub_cancel, inv_inv] at h2
  apply le_of_mul_le_mul_left _ (mul_pos (dp (hs l hl)) hp)
  have hw := (dualLower hs hl hm t).trans h2
  rw [pow_two, ← mul_assoc] at hw
  exact hw

theorem intervalRoot (l t : ℕ) (hl : 2 ≤ l) :
    ∃! z : ℚ, Root (Icc 2 l) t z := by
  have hs : good (Icc 2 l) := fun _ h => (mem_Icc.mp h).1
  have he := rootIff hs (mem_Icc.mpr ⟨hl,le_rfl⟩) (fun _ h => (mem_Icc.mp h).2) t
  exact ⟨_, (he _).mpr rfl, fun z hz => (he z).mp hz⟩

theorem intervalObstruction (l t : ℕ) (hl : 2 ≤ l) :
    ∀ z : ℚ, Root (Icc 2 l) t z →
      z < head (Icc 2 l) ∧ (∏ i ∈ (Icc 2 l).erase l, (i.factorial - 1 : ℝ)) ≤ (z.den:ℝ) := by
  have hs : good (Icc 2 l) := fun _ h => (mem_Icc.mp h).1
  have h1 : l ∈ Icc 2 l := mem_Icc.mpr ⟨hl,le_rfl⟩
  have h2 : ∀ i ∈ Icc 2 l, i ≤ l := fun _ h => (mem_Icc.mp h).2
  intro z hz
  rw [(rootIff hs h1 h2 t z).mp hz]
  refine ⟨sub_pos.mp (pointGap hs h1 h2 t).1, ?_⟩
  have h := pointDen hs h1 h2 t
  simp only [d, A] at h
  exact_mod_cast h

#print axioms entries
#print axioms reproduce
#print axioms rootIff
#print axioms intervalRoot
#print axioms intervalObstruction
end
end E68.Poles
