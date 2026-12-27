import Mathlib.RingTheory.PowerSeries.Inverse
import SailGauge
import CoupledPrime
namespace E68.Sail
open E68.Coupled E68.Prism Finset
noncomputable section
set_option maxHeartbeats 1750000

abbrev cf := (PowerSeries.coeff (R:=ℚ))

def full (p : ℕ) (f : Series) : Prop := ∀ i, regular p (cf i f)
def firstPole (p t : ℕ) (f : Series) : Prop :=
  (∀ i, i<t → regular p (cf i f)) ∧ ¬ regular p (cf t f)

variable {p t : ℕ} {f g : Series}
theorem full_0 (hp : p.Prime) : full p 0 := by intro i;rw [map_zero];exact regular.zero hp
theorem full_1 (hp : p.Prime) : full p 1 := by
  intro i
  rw [cf,PowerSeries.coeff_one]
  split
  · simpa using regular.nat hp 1
  · exact regular.zero hp

theorem full.add (hf : full p f) (hp : p.Prime) (hg : full p g) : full p (f+g) := by
  intro i;rw [map_add];exact (hf i).add hp (hg i)
theorem full.mul (hf : full p f) (hp : p.Prime) (hg : full p g) : full p (f*g) := by
  intro i;rw [cf,PowerSeries.coeff_mul]
  exact regular.sigma hp _ (fun j _ => (hf j.1).mul hp (hg j.2))
theorem full.pow (hf : full p f) (hp : p.Prime) (u : ℕ) : full p (f^u) := by
  induction u with
  | zero => rw [pow_zero];exact full_1 hp
  | succ u ih => rw [pow_succ];exact ih.mul hp hf

theorem firstPole.trim (hf : firstPole p t f) (hp : p.Prime) :
    full p (PowerSeries.trunc t f:Series) := by
  intro i
  rw [cf,Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · exact hf.1 _ (by assumption)
  · exact regular.zero hp

theorem division_pole (hp : p.Prime) (hf : cf 0 f=1)
    (h0 : cf 0 g=0) (he : ∀ i, i<t → regular p (cf i f))
    (hfg : firstPole p t (f*g)) : firstPole p t g := by
  have lo : ∀ i, i<t → regular p (cf i g) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hu := hfg.1 i hi
      rw [cf,PowerSeries.coeff_mul] at hu
      have hk : (0,i) ∈ antidiagonal i := mem_antidiagonal.mpr (by simp)
      have hx := regular_of_sum hp hk hu
      rw [cf] at hf
      simp only [hf,one_mul] at hx
      apply hx
      rintro ⟨a,b⟩ hab hn
      simp only [mem_antidiagonal] at hab
      simp only [ne_eq,Prod.mk.injEq] at hn
      exact (he a (by omega)).mul hp (ih b (by omega) (by omega))
  refine ⟨lo,fun h => hfg.2 ?_⟩
  rw [cf,PowerSeries.coeff_mul]
  apply regular.sigma hp
  rintro ⟨a,b⟩ hab
  simp only [mem_antidiagonal] at hab
  by_cases hb : b=0
  · rw [hb,show PowerSeries.coeff 0 g=0 from h0,mul_zero]
    exact regular.zero hp
  · apply (he a (by omega)).mul hp
    rcases (show b=t ∨ b<t by omega) with ht|ht
    · exact ht.symm ▸ h
    · exact lo b ht

def quotient : Series := PowerSeries.invOfUnit (sb 0) 1 * (z*sw 0)
theorem quotient_step : sb 0 * quotient = z*sw 0 := by
  have hu : PowerSeries.constantCoeff (sb 0) = (1:ℚˣ) := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,sb_zero];rfl
  rw [quotient,←mul_assoc,PowerSeries.mul_invOfUnit _ _ hu,one_mul]
theorem quotient_zero : cf 0 quotient = 0 := by simp [cf,quotient,z]

theorem eb (m : ℕ) : cf (2*m) (sb 0) = ((m.factorial:ℚ)⁻¹)^2 := by
  simp only [cf,sb_even,ec,Nat.factorial_zero,Nat.cast_one,zero_add,one_div]
theorem ew (m : ℕ) : cf (2*m) (z*sw 0) = part 2 1 m := by
  have he := congrArg (cf (2*m)) bessel_reg.1
  rw [cf,at_δ,two_mul (z*sw 0),map_add] at he
  rw [part,pow_one,div_eq_mul_inv,←inv_pow,←eb]
  push_cast at he
  unfold cf
  change _ = _ * PowerSeries.coeff (2*m) (sb 0)
  linarith

theorem odd_w (m : ℕ) : cf (2*m+1) (z*sw 0) = 0 := by
  rw [cf,PowerSeries.coeff_succ_X_mul,sw_even]

theorem B_low (hp : p.Prime) (i : ℕ) (hi : i<2*p) :
    regular p (cf i (sb 0)) := by
  rcases (show ∃ m, i=2*m ∨ i=2*m+1 from ⟨i/2,by omega⟩) with ⟨m,hm|hm⟩
  · rw [hm,eb];exact (regular.inv_fact hp (by omega)).pow hp 2
  · rw [hm,cf,sb_odd];exact regular.zero hp

theorem W_pole (hp : p.Prime) : firstPole p (2*p) (z*sw 0) := by
  constructor
  · intro i hi
    rcases (show ∃ m, i=2*m ∨ i=2*m+1 from ⟨i/2,by omega⟩) with ⟨m,hm|hm⟩
    · rw [hm,ew];exact regular.part_low hp (by omega) 2 1
    · rw [hm,odd_w];exact regular.zero hp
  · rw [ew]
    have he : regular p (1:ℚ)⁻¹ := by simpa using regular.nat hp 1
    simpa using part_pole (x:=1) (r:=0) (l:=1) (k:=2) hp he one_ne_zero (by decide)

theorem quotient_pole (hp : p.Prime) : firstPole p (2*p) quotient :=
  division_pole hp (sb_zero 0) quotient_zero (B_low hp) (by rw [quotient_step];exact W_pole hp)
end
#print axioms division_pole
#print axioms quotient_pole
end E68.Sail
