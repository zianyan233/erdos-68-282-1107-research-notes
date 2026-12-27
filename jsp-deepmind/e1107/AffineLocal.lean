import Local
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Nat Finset

/-! 归一到非负整系数后，单项 c*(a*x+b)^r/d 的有限局部判据。 -/
namespace Erdos1107.Affine

def fits (p r d n : ℕ) : Prop :=
  p^(d.factorization p) ∣ n ∧
    (p^(d.factorization p+1) ∣ n → p^(d.factorization p+r) ∣ n)

theorem of_fits {r d n : ℕ} (hd : 0<d) (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → fits p r d n) : d∣n ∧ Full r (n/d) := by
  have he : d ∣ n := by
    apply (factorization_le_iff_dvd hd.ne' hn.ne').mp
    intro p
    by_cases hp : p.Prime
    · exact (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp).1
    · rw [factorization_eq_zero_of_not_prime d hp]
      exact Nat.zero_le _
  refine ⟨he,?_⟩
  intro p hp
  obtain ⟨pp,pd,nn⟩ := mem_primeFactors.mp hp
  have hval : n.factorization p = d.factorization p + (n/d).factorization p := by
    have e := congrArg (fun m : ℕ => m.factorization p) (Nat.mul_div_cancel' he)
    rw [factorization_mul hd.ne' nn,Finsupp.add_apply] at e
    exact e.symm
  have h1 := (pp.dvd_iff_one_le_factorization nn).mp pd
  have h2 := (pp.pow_dvd_iff_le_factorization hn.ne').mp
    ((h p pp).2 ((pp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)))
  exact (pp.pow_dvd_iff_le_factorization nn).mpr (by omega)

structure Part where
  c : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  r : ℕ
  hc : 0<c
  hb : 0<b
  hd : 0<d
  hr : 0<r

def Part.num (z : Part) (x : ℕ) := z.c*(z.a*x+z.b)^z.r
def Part.value (z : Part) (x : ℕ) := z.num x / z.d
def Part.primes (z : Part) := (z.c*z.d).primeFactors
def Part.depth (z : Part) (p : ℕ) := z.d.factorization p+z.r

theorem Part.pos (z : Part) (x : ℕ) : 0 < z.num x := by
  have a := z.hc
  have b := z.hb
  unfold Part.num
  positivity

theorem Part.away (z : Part) {p : ℕ} (hp : p.Prime) (ha : p ∉ z.primes) (x : ℕ) :
    fits p z.r z.d (z.num x) := by
  have hz : ¬ p ∣ z.c*z.d := fun he =>
    ha (mem_primeFactors.mpr ⟨hp,he,(Nat.mul_pos z.hc z.hd).ne'⟩)
  have hc : ¬ p ∣ z.c := fun h => hz (dvd_mul_of_dvd_left h _)
  have hd : ¬ p ∣ z.d := fun h => hz (dvd_mul_of_dvd_right h _)
  unfold fits Part.num
  rw [factorization_eq_zero_of_not_dvd hd,pow_zero,zero_add,zero_add,pow_one]
  refine ⟨one_dvd _,fun h => ?_⟩
  have hp' := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left hc)
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp' z.r) _

theorem Part.lift (z : Part) {p x y m : ℕ} (hm : z.depth p ≤ m)
    (e : x ≡ y [MOD p^m]) (h : fits p z.r z.d (z.num y)) :
    fits p z.r z.d (z.num x) := by
  have v : z.num x ≡ z.num y [MOD p^m] :=
    (((e.mul_left z.a).add_right z.b).pow z.r).mul_left z.c
  unfold Part.depth at hm
  have hr := z.hr
  exact ⟨(v.dvd_iff (Nat.pow_dvd_pow p (by omega))).mpr h.1,fun h1 =>
    (v.dvd_iff (Nat.pow_dvd_pow p hm)).mpr
      (h.2 ((v.dvd_iff (Nat.pow_dvd_pow p (by omega))).mp h1))⟩

#print axioms of_fits
#print axioms Part.away
#print axioms Part.lift
end Erdos1107.Affine
