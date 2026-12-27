import CrownPrime
import CrownZeros
namespace E68.Crown
open Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [hp : Fact p.Prime] {i k : ℕ}

def ridge (p i k : ℕ) := ∑ j ∈ range (i+1), atom (p+j,k)
def top (p i k : ℕ) := ∑ j ∈ range (i+1), ((p+j+1).ascFactorial (i-j))^k

theorem ridge_eq (m i k : ℕ) :
    ridge m i k = (top m i k:ℚ) * ((↑((m+i).factorial^k:ℕ):ℚ))⁻¹ := by
  have hn : ∀ j : ℕ, (↑((m+j).factorial^k:ℕ):ℚ) ≠ 0 := fun j => by
    exact_mod_cast pow_ne_zero k (Nat.factorial_ne_zero _)
  rw [ridge,top,eq_mul_inv_iff_mul_eq₀ (hn i),sum_mul,Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  have he : (m+i).factorial^k =
      (m+j).factorial^k * ((m+j+1).ascFactorial (i-j))^k := by
    rw [←mul_pow,Nat.factorial_mul_ascFactorial,add_assoc,Nat.add_sub_of_le (by simpa using hj)]
  change (↑((m+j).factorial^k:ℕ):ℚ)⁻¹ * _ = _
  rw [he,Nat.cast_mul,inv_mul_cancel_left₀ (hn j)]

theorem digits (hi : i < p) (k : ℕ) :
    (top p i k:ZMod p) = (i.factorial:ZMod p)^k * Z p i k := by
  rw [top,Nat.cast_sum,Z,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ i := by simpa using hj
  have hu : (↑j.factorial:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial];omega
  have hx := congrArg (fun u : ℕ => (u : ZMod p))
    (Nat.ascFactorial_mul_ascFactorial (p+1) j (i-j))
  rw [show p+1+j=p+j+1 by omega,Nat.add_sub_of_le hj',Nat.cast_mul,asc,asc] at hx
  rw [Nat.cast_pow,←mul_pow]
  apply congrArg (fun z : ZMod p => z^k)
  rw [eq_mul_inv_iff_mul_eq₀ hu,mul_comm,hx]

theorem keep (hp9 : 9 ≤ p) (hi : i < p) (hz : Z p i k ≠ 0) :
    multiplicity p (ridge p i k).den = k := by
  have ha : ¬ p ∣ top p i k := by
    rw [←ZMod.natCast_eq_zero_iff,digits hi]
    have hu : (↑i.factorial:ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial];omega
    exact mul_ne_zero (pow_ne_zero k hu) hz
  rw [ridge_eq,exact_div (pow_ne_zero _ (Nat.factorial_ne_zero _)) ha,
    Nat.multiplicity_pow,prime_block hi hp9,mul_one]

theorem survive (hp9 : 9 ≤ p) (hi : i < p) (hz : Z p i k ≠ 0)
    {y : ℚ} (hy : multiplicity p y.den < k) :
    multiplicity p (ridge p i k + y).den = k := by
  have h := keep hp9 hi hz
  have h1 := multBound (p:=p) (Rat.add_den_dvd_lcm (ridge p i k) y)
  have h2 := multBound (p:=p) (Rat.sub_den_dvd_lcm (ridge p i k + y) y)
  rw [add_sub_cancel_right] at h2
  omega

#print axioms ridge_eq
#print axioms digits
#print axioms keep
#print axioms survive
end
end E68.Crown
