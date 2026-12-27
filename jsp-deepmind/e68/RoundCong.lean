import RoundTail
import RoundSharp

namespace E68.Squares
open E68.Differences E68.Stair E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1300000

def total (n : ℕ) : ℤ := ∑ i ∈ range (n-1), b n (i+2)
def lift (n : ℕ) : ℤ := 2*total n - (R n - (G n:ℤ)) / (n.factorial:ℤ)

theorem sum_eq {n : ℕ} (hn : 2 ≤ n) :
    E n = (n.factorial:ℝ)^2 * (S-resid n 0) - 2*n.factorial*total n + R n := by
  have he := (hasSum_nat_add_iff' (n-2+1)).mpr E68.Mirror.dsum
  rw [show n-2+1=n-1 by omega] at he
  have hh : resid n 0 = S - ∑ i ∈ range (n-1), 1/(d (i+2):ℝ) := by
    rw [res_init]
    apply HasSum.tsum_eq
    apply he.congr_fun
    intro t
    rw [show t+(n-1)+2=n+(t+1) by omega,d_fact]
  rw [hh,sub_sub_cancel,E,total,R]
  push_cast
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  have hd := dr (show 2 ≤ i+2 by omega)
  unfold energy
  field_simp
  ring

theorem g_range (n : ℕ) : (0:ℝ) ≤ g n ∧ (g n:ℝ) < n.factorial := by
  have hp : (0:ℤ) < n.factorial := by positivity
  constructor
  · exact_mod_cast Int.emod_nonneg (R n-(G n:ℤ)) hp.ne'
  · exact_mod_cast Int.emod_lt_of_pos (R n-(G n:ℤ)) hp

theorem residue_id {n : ℕ} (hn : 2 ≤ n) :
    (g n:ℝ) = E n + θ n - n.factorial*(n.factorial*S - lift n) := by
  have hq : (g n:ℝ) + n.factorial * ↑((R n-(G n:ℤ))/(n.factorial:ℤ)) = R n - (G n:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv (R n-(G n:ℤ)) (n.factorial:ℤ)
  rw [sum_eq hn,θ,lift,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linarith

theorem frac_bound {n : ℕ} (hn : 4 ≤ n) :
    0 < E n + θ n ∧ E n + θ n < cap n + 3 := by
  obtain ⟨h1,h2⟩ := θbound (by omega : 2 ≤ n)
  exact ⟨add_pos_of_nonneg_of_pos (Epos _) h1,add_lt_add_of_le_of_lt (upper hn) h2⟩

theorem score_bound {n : ℕ} (hn : 4 ≤ n) {z : ℤ}
    (hz : n.factorial*S = z) : (g n:ℝ) < cap n + 3 := by
  have ha := residue_id (by omega : 2 ≤ n)
  have hb := frac_bound hn
  have hc := g_range n
  rw [hz] at ha
  by_cases h : z < lift n
  · have hh : (1:ℝ) ≤ (lift n:ℝ)-z := by exact_mod_cast (show (1:ℤ) ≤ lift n-z by omega)
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ n.factorial by positivity)]
  · have hh : (lift n:ℝ) ≤ z := by exact_mod_cast le_of_not_gt h
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ n.factorial by positivity)]

#print axioms sum_eq
#print axioms residue_id
#print axioms score_bound
end
end E68.Squares
