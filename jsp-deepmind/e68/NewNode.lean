import Tail
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree

/- K: 用反序多项式。node j 对应文字中的 A_{j+2}。 -/
namespace E68.Newton
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 700000

def node (j : ℕ) : ℤ := (j+2).factorial
def a (j : ℕ) : ℝ := node j
def gap (j : ℕ) : ℝ := a j - 1
def basis (s : ℕ) : ℤ[X] := ∏ j ∈ range s, (X-C (node j))

theorem node_step (j : ℕ) : node (j+1) = ((j:ℤ)+3)*node j := by
  unfold node
  rw [show j+1+2=j+2+1 by omega, Nat.factorial_succ (j+2)]
  push_cast
  ring

theorem node_base (j : ℕ) : 2 ≤ node j := by
  unfold node
  exact_mod_cast (show 2 ≤ (j+2).factorial by have := Nat.self_le_factorial (j+2); omega)

theorem node_mono : StrictMono node := by
  intro i j hij
  unfold node
  exact_mod_cast Nat.factorial_lt_of_lt (show 0 < i+2 by omega) (by omega : i+2 < j+2)

theorem far {s j : ℕ} (hj : s < j) : 2 ≤ node j - node s := by
  have h1 := node_mono.monotone (show s+1 ≤ j by omega)
  rw [node_step] at h1
  nlinarith [node_base s,Int.natCast_nonneg s]

theorem a_step (j : ℕ) : a (j+1) = ((j:ℝ)+3)*a j := by
  unfold a; rw [node_step]; push_cast; ring
theorem a_base (j : ℕ) : 2 ≤ a j := by unfold a; exact_mod_cast node_base j
theorem a_mono : StrictMono a := by
  intro x y h
  unfold a
  exact_mod_cast node_mono h
theorem a_pos (j : ℕ) : 0 < a j := by linarith [a_base j]
theorem gap_pos (j : ℕ) : 0 < gap j := by unfold gap; linarith [a_base j]

theorem gap_step (j : ℕ) : 4*gap j ≤ gap (j+1) := by
  cases j with
  | zero => norm_num [gap,a,node,Nat.factorial]
  | succ j =>
    unfold gap; rw [a_step (j+1)]
    push_cast
    nlinarith [a_pos (j+1), Nat.cast_nonneg (α:=ℝ) j]

theorem low_sum (s : ℕ) : 2*∑ j ∈ range s, a j ≤ a s := by
  induction s with
  | zero => simpa using (a_pos 0).le
  | succ s ih =>
    rw [sum_range_succ,a_step]
    nlinarith [a_pos s,Nat.cast_nonneg (α:=ℝ) s]

theorem basis_step (s : ℕ) : basis (s+1) = basis s * (X-C (node s)) :=
  prod_range_succ _ _

theorem basis_deg (s : ℕ) : (basis s).natDegree = s := by
  induction s with
  | zero => simp [basis]
  | succ s ih =>
    rw [basis_step,natDegree_mul,ih,natDegree_X_sub_C]
    · exact prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
    · exact X_sub_C_ne_zero _

theorem basis_root {s j : ℕ} (hj : j < s) : (basis s).eval (node j) = 0 := by
  unfold basis
  rw [eval_prod]
  exact prod_eq_zero (mem_range.mpr hj) (by simp)

def value (P : ℤ[X]) (j : ℕ) : ℝ := ((P.eval (node j) : ℤ) : ℝ)
def normed (s j : ℕ) := value (basis s) j / a j ^ s

theorem normed_step (s j : ℕ) :
    normed (s+1) j = normed s j * (1-a s/a j) := by
  have hx := a_pos j
  have he : value (basis (s+1)) j = value (basis s) j * (a j-a s) := by
    unfold value a
    rw [basis_step,eval_mul,eval_sub,eval_X,eval_C]
    push_cast
    rfl
  unfold normed
  rw [he,pow_succ]
  field_simp

theorem normed_main {s j : ℕ} (hj : s ≤ j) :
    1 - (∑ i ∈ range s, a i)/a j ≤ normed s j ∧ normed s j ≤ 1 := by
  induction s with
  | zero => simp [normed,value,basis]
  | succ s ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hp := a_pos j
    have hx : 0 ≤ a s/a j := div_nonneg (a_pos s).le hp.le
    have hv : a s/a j ≤ 1 := (div_le_one hp).mpr (a_mono.monotone (by omega))
    have hw := mul_le_mul_of_nonneg_right hu hx
    rw [sum_range_succ, add_div,normed_step]
    exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hv)]⟩

theorem normed_bounds {s j : ℕ} (hj : s ≤ j) :
    1/2 ≤ normed s j ∧ normed s j ≤ 1 := by
  obtain ⟨hl,hu⟩ := normed_main hj
  have hx : (∑ i ∈ range s, a i)/a j ≤ 1/2 := by
    rw [div_le_iff₀ (a_pos j)]
    linarith [low_sum s, a_mono.monotone hj]
  exact ⟨by linarith,hu⟩

theorem basis_pos {s j : ℕ} (hj : s ≤ j) : 0 < value (basis s) j := by
  have hl := (normed_bounds hj).1
  unfold normed at hl
  have hx := a_pos j
  rw [le_div_iff₀ (by positivity)] at hl
  exact lt_of_lt_of_le (by positivity) hl

theorem basis_dvd {P : ℤ[X]} {s : ℕ}
    (hz : ∀ j < s, P.eval (node j) = 0) : basis s ∣ P := by
  induction s with
  | zero => simp [basis]
  | succ s ih =>
    obtain ⟨Q,hQ⟩ := ih (fun j hj => hz j (by omega))
    have hn : (basis s).eval (node s) ≠ 0 := by
      intro hh
      have hp := basis_pos (le_refl s)
      simp [value,hh] at hp
    have hh := hz s (by omega)
    rw [hQ,eval_mul] at hh
    have ht : X - C (node s) ∣ Q := dvd_iff_isRoot.mpr ((mul_eq_zero.mp hh).resolve_left hn)
    rw [hQ,basis_step]
    exact mul_dvd_mul_left _ ht

end
#print axioms normed_bounds
#print axioms basis_dvd
end E68.Newton
