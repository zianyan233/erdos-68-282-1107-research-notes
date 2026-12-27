import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! AA：高值点合模的有限正交和立方相位分离。 -/
noncomputable section
namespace Erdos1107.Return
open Finset
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

lemma inner (r s : ZMod q) (u v : ℂ) :
    ∑ j : ZMod q, (u * ZMod.stdAddChar (j*r)) * conj (v * ZMod.stdAddChar (j*s)) =
      (if r = s then (q : ℂ) * (u * conj v) else 0) := by
  have hc (x : ZMod q) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _),
      AddChar.inv_apply]
  have e (j : ZMod q) :
      (u * ZMod.stdAddChar (j*r)) * conj (v * ZMod.stdAddChar (j*s)) =
        ZMod.stdAddChar (j*(r-s)) * (u*conj v) := by
    rw [map_mul (starRingEnd ℂ), hc, sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [e]
  rw [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
      ZMod.card]
  by_cases h : r = s <;> simp [sub_eq_zero, h]

theorem packet {ι : Type*} [Fintype ι] (a : ι → ZMod q) (ha : Function.Injective a)
    (w : ι → ℂ) :
    ∑ j : ZMod q, ‖∑ i, w i * ZMod.stdAddChar (j*a i)‖^2 =
      (q : ℝ) * ∑ i, ‖w i‖^2 := by
  classical
  apply Complex.ofReal_injective
  have nc (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [nc, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [inner, ha.eq_iff]
  simp

variable {p : ℕ} [Fact p.Prime]

theorem cube_units (hp : p % 3 = 2) :
    Function.Injective (fun x : (ZMod (p^3))ˣ => ((x : ZMod (p^3))^3)) := by
  have h : (Nat.card (ZMod (p^3))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ (Fact.out : p.Prime) 2]
    have h3 : Nat.Prime 3 := by decide
    rw [Nat.coprime_comm, h3.coprime_iff_not_dvd]
    intro e
    rcases h3.dvd_mul.mp e with e|e
    · have := h3.dvd_of_dvd_pow e
      omega
    · omega
  intro x y hxy
  apply (powCoprime h).injective
  change x^3 = y^3
  apply Units.ext
  simpa using hxy

/-- 按单位余类收集权后，所有高值张的总成本 ≤ 所有余类的平方和乘模数。 -/
theorem return_count (hp : p % 3 = 2) (w : ZMod (p^3) → ℂ)
    (V : ℝ) (S : Finset (ZMod (p^3)))
    (hs : ∀ j ∈ S, V ≤ ‖∑ x : (ZMod (p^3))ˣ,
       w x * ZMod.stdAddChar (j*(x : ZMod (p^3))^3)‖) (hV : 0 ≤ V) :
    (S.card : ℝ) * V^2 ≤ ((p^3 : ℕ) : ℝ) * ∑ x, ‖w x‖^2 := by
  let a (x : (ZMod (p^3))ˣ) := (x : ZMod (p^3))^3
  let g (j : ZMod (p^3)) :=
    ‖∑ x : (ZMod (p^3))ˣ, w x * ZMod.stdAddChar (j*a x)‖^2
  calc
    (S.card : ℝ) * V^2 = ∑ _j ∈ S, V^2 := by simp
    _ ≤ ∑ j ∈ S, g j := sum_le_sum fun j hj => pow_le_pow_left₀ hV (hs j hj) _
    _ ≤ ∑ j, g j := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ((p^3 : ℕ) : ℝ) * ∑ x : (ZMod (p^3))ˣ, ‖w x‖^2 :=
      packet a (cube_units hp) (fun x => w x)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      let F (x : (ZMod (p^3))ˣ) := (x : ZMod (p^3))
      have hF : Function.Injective F := fun _ _ h => Units.ext h
      have h := sum_le_univ_sum_of_nonneg (s := univ.image F)
          (f := fun x => ‖w x‖^2) (fun _ => sq_nonneg _)
      rw [sum_image hF.injOn] at h
      exact h

theorem separate (x y m l : ℤ) (h : x-y=m^3*l) :
    4*(x^3-y^3) = m^3*(3*l*(x+y)^2 + m^6*l^3) := by
  linear_combination (3*(x+y)^2 + (x-y)^2 + (x-y)*(m^3*l) + (m^3*l)^2)*h

#print axioms packet
#print axioms cube_units
#print axioms return_count
#print axioms separate
end Erdos1107.Return

