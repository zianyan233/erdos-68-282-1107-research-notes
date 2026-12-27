import ReturnKernel
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! 所有奇素数幂模数上的乘方合模放宽及四次差分相位。 -/
noncomputable section
namespace Erdos1107.Return
open Finset
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]

theorem energy (a : ι → ZMod q) (w : ι → ℂ) :
    ∑ j : ZMod q, ‖∑ i, w i * ZMod.stdAddChar (j*a i)‖^2 =
      (q : ℝ) * ∑ i, ∑ k, if a i = a k then (w i * conj (w k)).re else 0 := by
  have e : ((∑ j : ZMod q, ‖∑ i, w i * ZMod.stdAddChar (j*a i)‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ k, if a i = a k then (q : ℂ) * (w i * conj (w k)) else 0 := by
    have nc (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [nc, map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [inner]
  have e' := congrArg Complex.re e
  simp only [Complex.ofReal_re, Complex.re_sum] at e'
  rw [e', mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  split <;> simp

theorem bounded_energy (a : ι → ZMod q) (w : ι → ℂ) (r : ℕ)
    (ha : ∀ i, #{k | a i = a k} ≤ r) :
    ∑ j : ZMod q, ‖∑ i, w i * ZMod.stdAddChar (j*a i)‖^2 ≤
      (q : ℝ) * ((r : ℝ) * ∑ i, ‖w i‖^2) := by
  rw [energy]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let F (i k : ι) := if a i = a k then ‖w i‖^2 else (0:ℝ)
  have b : ∑ i, ∑ k, F i k ≤ (r : ℝ) * ∑ i, ‖w i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp [F]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha i)) (sq_nonneg _)
  have c : ∑ i, ∑ k, (if a i = a k then (w i * conj (w k)).re else 0) ≤
      ∑ i, ∑ k, (F i k + F k i)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    by_cases h : a i = a k
    · simp only [F, h, ↓reduceIte]
      have hh := Complex.normSq_sub (w i) (w k)
      simp only [Complex.normSq_eq_norm_sq] at hh
      linarith [sq_nonneg ‖w i - w k‖]
    · simp [F,h,Ne.symm h]
  simp_rw [← sum_div, sum_add_distrib] at c
  rw [sum_comm (f := fun i k => F k i)] at c
  linarith

theorem unit_power_fibres {p r m : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hr : 0 < r)
    (x : (ZMod (p^m))ˣ) :
    #{y : (ZMod (p^m))ˣ | (x : ZMod (p^m))^r = (y : ZMod (p^m))^r} ≤ r := by
  have : IsCyclic (ZMod (p^m))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p (Fact.out : p.Prime) hp m
  apply le_trans _ (IsCyclic.card_pow_eq_one_le (α := (ZMod (p^m))ˣ) hr)
  apply card_le_card_of_injOn (fun y => x/y) _ div_right_injective.injOn
  intro y hy
  have h : x^r = y^r := by
    apply Units.ext
    simpa using (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _,by rw [div_pow, div_eq_one]; exact h⟩

theorem power_bound {p r m : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hr : 0 < r)
    (w : ZMod (p^m) → ℂ) :
    ∑ j : ZMod (p^m), ‖∑ x : (ZMod (p^m))ˣ,
       w x * ZMod.stdAddChar (j*(x : ZMod (p^m))^r)‖^2 ≤
      ((p^m : ℕ) : ℝ) * ((r : ℝ) * ∑ x, ‖w x‖^2) := by
  refine le_trans (bounded_energy _ _ r (unit_power_fibres hp hr)) ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let F (x : (ZMod (p^m))ˣ) := (x : ZMod (p^m))
  have hF : Function.Injective F := fun _ _ h => Units.ext h
  have h := sum_le_univ_sum_of_nonneg (s := univ.image F)
      (f := fun x => ‖w x‖^2) (fun _ => sq_nonneg _)
  rw [sum_image hF.injOn] at h
  exact h

def phase (z p l : ℤ) := l*(z^3+p^8*l^2*z)

theorem quartic (x y p l : ℤ) (h : x-y=p^4*l) :
    2*(x^4-y^4) = p^4 * phase (x+y) p l := by
  unfold phase
  linear_combination
    ((x+y)^3 + (x+y)*((x-y)^2+(x-y)*(p^4*l)+(p^4*l)^2))*h

theorem differenced (z p l h : ℤ) :
    phase (z+h) p l - phase z p l =
      3*l*h*(z^2+h*z) + l*h^3 + p^8*l^3*h := by
  unfold phase
  ring

#print axioms energy
#print axioms bounded_energy
#print axioms unit_power_fibres
#print axioms power_bound
#print axioms quartic
#print axioms differenced
end Erdos1107.Return

