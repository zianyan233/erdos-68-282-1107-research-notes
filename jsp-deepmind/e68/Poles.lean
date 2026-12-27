import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FormalConjecturesForMathlib.Data.Nat.Full

/-! 阶乘矩阵的有理多项式证明：互素、显式逆元及有限插值。 -/
namespace E68.Poles
open Polynomial Finset
noncomputable section

def A (n : ℕ) : ℚ := n.factorial
def a (n : ℕ) : ℚ := (A n)⁻¹
def d (n : ℕ) : ℚ := A n - 1
def H (n : ℕ) : ℚ[X] := X^n - C (a n)
def dim (s : Finset ℕ) := ∑ i ∈ s, i
def P (s : Finset ℕ) (i : ℕ) := ∏ j ∈ s.erase i, H j
def good (s : Finset ℕ) := ∀ i ∈ s, 2 ≤ i
def red (i : ℕ) (f : ℚ[X]) := f %ₘ H i
def L (i : ℕ) (f : ℚ[X]) := eval 1 (red i f)
def I (i : ℕ) := Ideal.span ({H i} : Set ℚ[X])
def phi (i : ℕ) := Ideal.Quotient.mk (I i)

theorem Ap (i : ℕ) : 0 < A i := by unfold A; exact_mod_cast Nat.factorial_pos i
theorem A1 {i : ℕ} (h : 2 ≤ i) : 1 < A i := by
  unfold A
  exact_mod_cast (show 1 < i.factorial from h.trans (Nat.self_le_factorial i))
theorem ap (i : ℕ) : 0 < a i := inv_pos.mpr (Ap i)
theorem a1 {i : ℕ} (h : 2 ≤ i) : a i < 1 := inv_lt_one_of_one_lt₀ (A1 h)
theorem dp {i : ℕ} (h : 2 ≤ i) : 0 < d i := sub_pos.mpr (A1 h)

theorem facGeometric {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    i.factorial ^ j < j.factorial ^ i := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h : i.factorial < (i+1)^i :=
      (Nat.factorial_le_pow i).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega))
    rw [Nat.factorial_succ, mul_pow, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (Nat.factorial_pos i))
  | succ j hj ih =>
    have h : i.factorial < (j+1)^i :=
      (Nat.factorial_le_pow i).trans_lt (Nat.pow_lt_pow_left (by omega) (by omega))
    rw [Nat.factorial_succ, mul_pow, pow_succ']
    exact Nat.mul_lt_mul_of_lt_of_lt h ih

theorem aSep {i j : ℕ} (hj : 2 ≤ j) (hji : j < i) : a i ^ j < a j ^ i := by
  unfold a
  rw [inv_pow, inv_pow]
  apply (inv_lt_inv₀ (pow_pos (Ap i) _) (pow_pos (Ap j) _)).mpr
  unfold A
  exact_mod_cast facGeometric (by omega : 1 ≤ j) hji

theorem aNe {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j) :
    a i ^ j - a j ^ i ≠ 0 := by
  apply sub_ne_zero.mpr
  rcases lt_or_gt_of_ne hne with h|h
  · exact (aSep hi h).ne'
  · exact (aSep hj h).ne

theorem Hmonic {i : ℕ} (hi : 2 ≤ i) : (H i).Monic :=
  monic_X_pow_sub_C _ (by omega)
theorem Hdeg (i : ℕ) : (H i).natDegree = i := natDegree_X_pow_sub_C _
theorem Hne1 {i : ℕ} (hi : 2 ≤ i) : H i ≠ 1 := by
  intro he
  have h := Hdeg i
  rw [he, natDegree_one] at h
  omega
theorem redDeg {i : ℕ} (hi : 2 ≤ i) (f : ℚ[X]) : (red i f).natDegree < i := by
  simpa only [red, Hdeg] using natDegree_modByMonic_lt f (Hmonic hi) (Hne1 hi)

theorem phi_eq {i : ℕ} {f g : ℚ[X]} : phi i f = phi i g ↔ H i ∣ f - g := by
  exact Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem phi_zero {i : ℕ} {f : ℚ[X]} : phi i f = 0 ↔ H i ∣ f := by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem phiH (i : ℕ) : phi i (H i) = 0 := phi_zero.mpr dvd_rfl
theorem phiX (i : ℕ) : (phi i X)^i = phi i (C (a i)) := by
  have h := phiH i
  rw [H, map_sub, map_pow] at h
  exact sub_eq_zero.mp h

@[simp] theorem phiRed (i : ℕ) (f : ℚ[X]) : phi i (red i f) = phi i f := by
  rw [red, modByMonic_eq_sub_mul_div, map_sub, map_mul, phiH, zero_mul, sub_zero]

theorem redEq {i : ℕ} (hi : 2 ≤ i) {f g : ℚ[X]} (h : phi i f = phi i g) :
    red i f = red i g := by
  apply sub_eq_zero.mp
  rw [red, red, ← sub_modByMonic]
  exact (modByMonic_eq_zero_iff_dvd (Hmonic hi)).mpr (phi_eq.mp h)

theorem redSelf {i : ℕ} (hi : 2 ≤ i) {f : ℚ[X]} (h : f.natDegree < i) : red i f = f := by
  apply (modByMonic_eq_self_iff (Hmonic hi)).mpr
  apply Polynomial.degree_lt_degree
  rwa [Hdeg]

theorem redC {i : ℕ} (hi : 2 ≤ i) (c : ℚ) (f : ℚ[X]) :
    red i (C c * f) = C c * red i f := by
  have h : (C c * red i f).natDegree < i := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C, zero_add]
    exact redDeg hi f
  exact (redEq hi (g:=C c * red i f) (by rw [map_mul, map_mul, phiRed])).trans (redSelf hi h)

theorem redSum {ι : Type*} {i : ℕ} (hi : 2 ≤ i) (t : Finset ι) (f : ι → ℚ[X]) :
    red i (∑ k ∈ t, f k) = ∑ k ∈ t, red i (f k) := by
  have h : (∑ k ∈ t, red i (f k)).natDegree < i := by
    have hl := natDegree_sum_le_of_forall_le t (n:=i-1) (fun k => red i (f k))
      (fun k _ => by have := redDeg hi (f k); omega)
    exact hl.trans_lt (by omega)
  exact (redEq hi (g:=∑ k ∈ t, red i (f k)) (by simp only [map_sum, phiRed])).trans
    (redSelf hi h)

theorem LX {i : ℕ} (hi : 2 ≤ i) (k : ℕ) : L i (X ^ k) = a i ^ (k/i) := by
  have h : phi i (X^k) = phi i (C (a i ^ (k/i)) * X^(k%i)) := by
    rw [map_pow, map_mul, map_pow, map_pow, map_pow, ← phiX, ← pow_mul, ← pow_add,
      Nat.div_add_mod]
  unfold L
  rw [redEq hi h, redSelf hi ((natDegree_C_mul_X_pow_le _ _).trans_lt
    (Nat.mod_lt k (by omega : 0 < i)))]
  simp

def series (i j : ℕ) : ℚ[X] := ∑ t ∈ range i, (X ^ j)^t * C (a j)^(i-1-t)
def U1 (i j : ℕ) := C ((a i ^ j - a j ^ i)⁻¹) * series i j
def U (s : Finset ℕ) (i : ℕ) := ∏ j ∈ s.erase i, U1 i j
def W (i t : ℕ) : ℚ[X] := C ((a i ^ t)⁻¹) * X ^ ((i-1)*t)

theorem invOne {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j) :
    phi i (U1 i j) * phi i (H j) = 1 := by
  have h : phi i (series i j * H j) = phi i (C (a i ^ j - a j ^ i)) := by
    unfold series H
    rw [geom_sum₂_mul, pow_right_comm, map_sub, map_pow, map_pow, phiX]
    simp only [map_sub, map_pow]
  rw [map_mul] at h
  rw [U1, map_mul, mul_assoc, h, ← map_mul, ← map_mul, inv_mul_cancel₀ (aNe hi hj hne),
    map_one, map_one]

theorem invW {i : ℕ} (hi : 2 ≤ i) (t : ℕ) :
    phi i (W i t) * phi i (X^t) = 1 := by
  have he : (i-1)*t+t=i*t := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t (by omega))]
  rw [W, map_mul, mul_assoc, ← map_mul, ← pow_add, he, pow_mul, map_pow, map_pow,
    phiX, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
    inv_mul_cancel₀ (pow_pos (ap i) t).ne', map_one, map_one]

theorem pair {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j) : IsCoprime (H i) (H j) := by
  have hu := invOne hi hj hne
  have h : H i ∣ U1 i j * H j - 1 := phi_eq.mp (by rw [map_mul, map_one, hu])
  obtain ⟨u, hu'⟩ := h
  exact ⟨-u, U1 i j, by linear_combination hu'⟩

variable {s : Finset ℕ}

theorem invP (hs : good s) {i : ℕ} (hi : i ∈ s) :
    phi i (U s i) * phi i (P s i) = 1 := by
  rw [U, P, map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  exact invOne (hs i hi) (hs j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm

theorem otherP {i j : ℕ} (hi : i ∈ s) (hne : i ≠ j) : phi i (P s j) = 0 :=
  phi_zero.mpr (Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨hne,hi⟩))

def glue (s : Finset ℕ) (f : ℕ → ℚ[X]) : ℚ[X] :=
  ∑ i ∈ s, P s i * red i (f i)

theorem phiGlue {i : ℕ} (hi : i ∈ s) (f : ℕ → ℚ[X]) :
    phi i (glue s f) = phi i (P s i) * phi i (f i) := by
  rw [glue, map_sum, Finset.sum_eq_single_of_mem i hi, map_mul, phiRed]
  intro j _ hne
  rw [map_mul, otherP hi hne.symm, zero_mul]

theorem glueDeg (hs : good s) (hn : s.Nonempty) (f : ℕ → ℚ[X]) :
    (glue s f).natDegree < dim s := by
  have ht : 0 < dim s := by
    obtain ⟨i,hi⟩ := hn
    have hh := Finset.single_le_sum (f:=fun j : ℕ => j) (s:=s) (fun _ _ => Nat.zero_le _) hi
    exact lt_of_lt_of_le (by have := hs i hi; omega : 0 < i) hh
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le s (n:=dim s - 1) _ _) (by omega)
  intro i hi
  have he : (P s i).natDegree + i = dim s := by
    rw [P, natDegree_prod_of_monic _ _ (fun j h => Hmonic (hs j (mem_erase.mp h).2))]
    simp only [Hdeg, dim]
    exact Finset.sum_erase_add s (fun i => i) hi
  apply natDegree_mul_le.trans
  have := redDeg (hs i hi) (f i)
  omega

theorem interp (hs : good s) {f : ℚ[X]} (hf : f.natDegree < dim s) :
    f = glue s (fun i => U s i * f) := by
  have hn : s.Nonempty := by
    by_contra! he
    simp [he,dim] at hf
  let g := glue s (fun i => U s i * f)
  have hd : (∏ j ∈ s, H j) ∣ f - g := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hne
      exact pair (hs _ hi) (hs _ hj) hne
    · intro i hi
      apply phi_eq.mp
      unfold g
      rw [phiGlue hi, map_mul, ← mul_assoc, mul_comm (phi i (P s i)), invP hs hi, one_mul]
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt hd
  rw [natDegree_prod_of_monic _ _ (fun i h => Hmonic (hs i h))]
  simp only [Hdeg]
  exact (natDegree_sub_le _ _).trans_lt (max_lt hf (glueDeg hs hn _))

#print axioms LX
#print axioms interp
end
end E68.Poles
