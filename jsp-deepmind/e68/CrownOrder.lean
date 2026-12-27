import Mathlib.Data.Nat.Prime.Factorial
import CrownBad
import CrownExp
namespace E68.Crown
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1400000
variable (p : ℕ) [hp : Fact p.Prime] {a b i j n h B : ℕ}
def base (i a : ℕ) : ZMod p := (↑(i+1+a).factorial : ZMod p)⁻¹

theorem units (hi : i+1+a < p) : base p i a ≠ 0 := by
  unfold base
  apply inv_ne_zero
  rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial]
  omega

theorem mult (i a b : ℕ) :
    (↑(i+1+a).factorial:ZMod p) * (chain p a b).eval (↑i) =
      ↑(i+1+(a+b)).factorial := by
  rw [chain,eval_prod,←add_assoc (i+1) a b,←Nat.factorial_mul_ascFactorial (i+1+a) b,
      Nat.ascFactorial_eq_prod_range,Nat.cast_mul,Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [eval_add,eval_X,eval_C,show i+1+a+1+j = i+(a+2+j) by omega,Nat.cast_add i (a+2+j)]

theorem separated (hn : i < n) (hi : i ∉ bad p n h B) (hi' : i+1+(a+(b+1)) < p)
    (ha : a < h) (hb : b < h) {t : ℕ} (ht : t < B) :
    base p i a ^ (t+1) ≠ base p i (a+(b+1)) ^ (t+1) := by
  intro he
  have h0 : (test p a b t) ≠ 0 := by
    intro hz
    have hl := test_deg p a b t
    rw [hz,natDegree_zero] at hl
    exact (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos t)).ne hl
  apply hi
  refine mem_filter.mpr ⟨mem_range.mpr hn,mem_biUnion.mpr ⟨a,mem_range.mpr ha,
    mem_biUnion.mpr ⟨b,mem_range.mpr hb,mem_biUnion.mpr ⟨t,mem_range.mpr ht,?_⟩⟩⟩⟩
  rw [Multiset.mem_toFinset,mem_roots h0,IsRoot,test,eval_sub,eval_pow,eval_one,sub_eq_zero]
  simp only [base,inv_pow,inv_inj] at he
  have hz : (↑(i+1+a).factorial : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial];omega
  apply mul_left_cancel₀ (pow_ne_zero (t+1) hz)
  rw [←mul_pow,mult,mul_one,he]

theorem usable (hp' : n ≤ p) (hn : i < n) (hi : i ∉ bad p n h B)
    (hi' : i+j+1 < n) (hj : j < h) :
    apart (range (j+1)) (base p i) B := by
  have hs {v w : ℕ} (hv : v < j+1) (hw : w < j+1) (hle : v < w)
      (t : ℕ) (ht : t ≤ B) (ht0 : 0 < t) : base p i v ^ t ≠ base p i w ^ t := by
    have ht' := separated p (a:=v) (b:=w-v-1) (t:=t-1) hn hi (by omega)
      (by omega) (by omega) (by omega)
    rwa [show v+(w-v-1+1)=w by omega,show t-1+1=t by omega] at ht'
  intro v hv w hw hne t ht ht0
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact hs (mem_range.mp hv) (mem_range.mp hw) hh _ ht ht0
  exact Ne.symm (hs (mem_range.mp hw) (mem_range.mp hv) hh _ ht ht0)

#print axioms mult
#print axioms separated
#print axioms usable
end
end E68.Crown
