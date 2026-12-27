import MirrorBase
import Mathlib.Algebra.Order.Round

namespace E68.Squares
open E68.Differences E68.Transfer E68.Stair E68.Hyper Finset
set_option maxHeartbeats 1200000

def b (n i : ℕ) : ℤ := round ((n.factorial:ℚ)/d i)
def R (n : ℕ) : ℤ := ∑ i ∈ range (n-1), (d (i+2):ℤ)*b n (i+2)^2
def G (n : ℕ) : ℕ := (n.factorial * Z n n) / U n n
def g (n : ℕ) : ℤ := (R n - (G n:ℤ)) % (n.factorial:ℤ)
noncomputable section

def C (n : ℕ) : ℝ := Real.sqrt (2*n.factorial)
def energy (n i : ℕ) : ℝ := (d i:ℝ)*((n.factorial:ℝ)/d i - b n i)^2
def E (n : ℕ) : ℝ := ∑ i ∈ range (n-1), energy n (i+2)
def phase (n i : ℕ) : ℝ := n.factorial/((i.factorial:ℝ)*d i)

theorem b_real (n i : ℕ) : b n i = round ((n.factorial:ℝ)/d i) := by
  have hm : StrictMono (Rat.castHom ℝ) := by
    intro a b h; simp; exact h
  simpa [b] using (Int.map_round (Rat.castHom ℝ) hm ((n.factorial:ℚ)/d i)).symm

theorem Cpos (n : ℕ) : 0 < C n := by unfold C; positivity
theorem Csq (n : ℕ) : C n^2 = 2*n.factorial := Real.sq_sqrt (by positivity)

theorem d_fact {i : ℕ} : (d i:ℝ) = (i.factorial:ℝ)-1 := by
  rw [d,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one]

theorem d_mul {i : ℕ} (hi : 2 ≤ i) :
    ((i:ℝ)+1)*d i < (d (i+1):ℝ) := by
  have ht : (2:ℝ) ≤ i := by exact_mod_cast hi
  rw [d_fact,d_fact,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  linarith

theorem d_twice {i : ℕ} (hi : 2 ≤ i) : 2*(d i:ℝ) ≤ (d (i+1):ℝ) := by
  apply le_trans _ (d_mul hi).le
  apply mul_le_mul_of_nonneg_right _ (dr hi).le
  linarith [show (2:ℝ) ≤ i by exact_mod_cast hi]

theorem energy_eq {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    energy n i = d i*(phase n i - (round (phase n i):ℝ))^2 := by
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hin
  have he : (n.factorial:ℝ)/d i = phase n i + k := by
    have hd := dr hi
    rw [phase,hk,Nat.cast_mul]
    field_simp
    rw [d_fact]; ring
  rw [energy,b_real,he,round_add_natCast,Int.cast_add,Int.cast_natCast]
  ring

theorem energy_lo {n i : ℕ} (hi : 2 ≤ i) : energy n i ≤ (d i:ℝ)/4 := by
  rw [energy,b_real]
  have ha := abs_sub_round ((n.factorial:ℝ)/d i)
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hb
  linarith only [mul_le_mul_of_nonneg_left hb (dr hi).le]

theorem energy_hi {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    energy n i ≤ (n.factorial:ℝ)^2 / (d i:ℝ)^3 := by
  have hd := dr hi
  have hx : |phase n i - (round (phase n i):ℝ)| ≤ phase n i := by
    have hp : 0 < phase n i := by unfold phase; positivity
    simpa [abs_of_pos hp] using round_le (phase n i) 0
  have hb := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hb
  rw [energy_eq hi hin]
  refine le_trans (mul_le_mul_of_nonneg_left hb hd.le) ?_
  rw [phase]
  field_simp
  have hl : (d i:ℝ) ≤ i.factorial := by rw [d_fact]; linarith
  nlinarith only [pow_le_pow_left₀ hd.le hl 2]

theorem Epos (n : ℕ) : 0 ≤ E n := by
  unfold E
  apply sum_nonneg
  intro i _; unfold energy; positivity

#print axioms b_real
#print axioms energy_eq
#print axioms energy_lo
#print axioms energy_hi
end
end E68.Squares
