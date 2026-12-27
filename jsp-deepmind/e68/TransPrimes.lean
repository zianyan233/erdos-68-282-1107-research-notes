import TransGap
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic

namespace E68.Transfer
open Finset
set_option maxHeartbeats 930000

def smallP (n : ℕ) := (d n).primeFactors.filter (fun p => p ≤ 4*n)
def bigP (n : ℕ) := (d n).primeFactors.filter (fun p => 4*n < p)

theorem bigger {p n : ℕ} (hp : p ∈ (d n).primeFactors) : n < p := by
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra! h
  have he : d n+1=n.factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
  have h3 := Nat.dvd_factorial h1.pos h
  rw [← he] at h3
  exact h1.not_dvd_one ((Nat.dvd_add_right h2).mp h3)

theorem pf_bound {A b : ℕ} {s : Finset ℕ}
    (ha : 0 < A) (hs : s ⊆ A.primeFactors) (hb : ∀ p ∈ s, b ≤ p) :
    b^s.card ≤ A := by
  have hd : (∏ p ∈ s, p) ∣ ∏ p ∈ A.primeFactors, p := prod_dvd_prod_of_subset s _ _ hs
  refine le_trans ?_ (Nat.le_of_dvd ha (hd.trans (Nat.prod_primeFactors_dvd _)))
  conv => lhs; rw [← prod_const]
  exact prod_le_prod hb

theorem num_big {n : ℕ} (hn : 2 ≤ n) : (bigP n).card ≤ n := by
  have he := pf_bound (dpos hn) (show bigP n ⊆ (d n).primeFactors from filter_subset _ _)
    (b := n) (fun p hp => (bigger (mem_filter.mp hp).1).le)
  have hb : d n ≤ n^n := (Nat.sub_le _ _).trans (Nat.factorial_le_pow _)
  exact (Nat.pow_le_pow_iff_right hn).mp (he.trans hb)

def cen (n : ℕ) := (n+n).choose n

theorem cen_pos (n : ℕ) : 0 < cen n := Nat.choose_pos (by omega)
theorem cen_hi (n : ℕ) : cen n ≤ 4^n := by
  have hm := Nat.choose_le_two_pow (n+n) n
  rw [←two_mul,pow_mul,two_mul] at hm
  exact hm

theorem num_small {n : ℕ} (hn : 4^24 ≤ n) : 8 * (smallP n).card ≤ n := by
  have hd : smallP n ⊆ (cen n * cen (n+n)).primeFactors := by
    intro p hp
    obtain ⟨hp,h4⟩ := mem_filter.mp hp
    have h := bigger hp
    have hq := (Nat.mem_primeFactors.mp hp).1
    apply hq.mem_primeFactors _ (Nat.mul_pos (cen_pos _) (cen_pos _)).ne'
    by_cases hl : p ≤ n+n
    · exact dvd_mul_of_dvd_left (hq.dvd_choose_add h h hl) _
    · exact dvd_mul_of_dvd_right (hq.dvd_choose_add (by omega) (by omega) (by omega)) _
  have he := pf_bound (Nat.mul_pos (cen_pos _) (cen_pos _)) hd
    (b := 4^24) (fun p hp => hn.trans (bigger (mem_filter.mp hp).1).le)
  have hq := he.trans (Nat.mul_le_mul (cen_hi _) (cen_hi _))
  rw [←pow_mul,←pow_add] at hq
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp hq
  omega

#print axioms num_big
#print axioms num_small
end E68.Transfer
