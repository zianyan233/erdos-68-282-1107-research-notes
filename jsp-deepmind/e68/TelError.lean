import TelPhase
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

namespace E68.Telescope
open Finset Filter E68.Hyper
noncomputable section
set_option maxHeartbeats 900000

theorem E_eq : E = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  simp [E]

theorem E_bounds : 2 < E ∧ E < 11/4 := by
  rw [E_eq]
  exact ⟨Real.exp_one_gt_two,by linarith [Real.exp_one_lt_d9]⟩

def leftover (M n : ℕ) : ℝ :=
  (M:ℝ)*(1/((n+2).factorial-1:ℝ)) - (M*(1/((n+2).factorial:ℝ))+fee M n)

theorem left_sum (M : ℕ) : HasSum (leftover M) (M*S-phase M) := by
  have he := (hasSum_nat_add_iff' 2).mpr E_sum
  have he' : (∑ n ∈ range 2,1/(n.factorial:ℝ)) = 2 := by norm_num [sum_range_succ]
  rw [he'] at he
  exact (originalSummable.hasSum.mul_left (M:ℝ)).sub
    ((he.mul_left (M:ℝ)).add (fee_sum M).hasSum)

theorem left_col (M n : ℕ) :
    0 ≤ leftover M n ∧ leftover M n ≤ 1/((n+2).factorial:ℝ) := by
  let a := (n+2).factorial
  have ha : 1 < a := by have := factorialLower n; have : 0 < 2^n := (by positivity);omega
  have hd : (0:ℝ) < a-1 := by have : (1:ℝ) < a := by exact_mod_cast ha
                              linarith
  have he : (cut M n:ℝ)*((a:ℝ)-1) ≤ M := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub ha.le]
    exact_mod_cast Nat.div_mul_le_self M (a-1)
  have hl : (M:ℝ) < ((cut M n:ℝ)+1)*((a:ℝ)-1) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub ha.le]
    exact_mod_cast Nat.lt_mul_div_succ M (by omega : 0 < a-1) |>.trans_eq (mul_comm _ _)
  have h1 : (0:ℝ) < a := by linarith
  change 0 ≤ (M:ℝ)*(1/(a-1))-(M*(1/(a:ℝ))+(cut M n:ℝ)/a) ∧
    (M:ℝ)*(1/(a-1))-(M*(1/(a:ℝ))+(cut M n:ℝ)/a) ≤ 1/(a:ℝ)
  constructor <;> field_simp <;> linarith only [he,hl]

theorem phase_bound (M : ℕ) :
    0 ≤ (M:ℝ)*S-phase M ∧ (M:ℝ)*S-phase M < 1/4 := by
  have h := left_sum M
  have hl : 0 ≤ (M:ℝ)*S-phase M := by rw [← h.tsum_eq]; exact tsum_nonneg (fun n => (left_col M n).1)
  have he := (hasSum_nat_add_iff' 3).mpr E_sum
  have he' : (∑ n ∈ range 3,1/(n.factorial:ℝ)) = 5/2 := by norm_num [sum_range_succ]
  rw [he'] at he
  have hu := (hasSum_nat_add_iff' 1).mpr h
  have hf : leftover M 0 = 0 := by
    simp [leftover,fee,cut]
    ; ring
  rw [sum_range_one,hf,sub_zero] at hu
  have hb := hasSum_le (fun t => (left_col M (t+1)).2) hu he
  exact ⟨hl,by linarith [E_bounds.2]⟩

def term (M : ℕ) (p : ℕ → ℤ) (n : ℕ) : ℝ :=
  ((p (n+2):ℝ)+M/((n+2).factorial-1:ℝ))/(n+2).factorial

theorem original {M : ℕ} {u : ℤ} {p : ℕ → ℤ} (hc : Cert M u p) :
    HasSum (term M p) (M*S-u) ∧ ∀ n, 0 ≤ term M p n := by
  obtain ⟨_,h0,h1,hp,hn⟩ := hc
  have h := (hasSum_nat_add_iff' 2).mpr (hp.sub (data_sum M u))
  have hz : ∑ n ∈ range 2,(cost p n-cost (data M u) n) = 0 := by
    simp [sum_range_succ,cost,data,h0,h1]
  rw [hz,sub_zero] at h
  have he (n : ℕ) : term M p n =
      leftover M n+(cost p (n+2)-cost (data M u) (n+2)) := by
    have ha : 1 < (n+2).factorial := by have := factorialLower n; have : 0 < 2^n := (by positivity);omega
    have hd : 0 < ((n+2).factorial:ℝ)-1 :=
      sub_pos.mpr (by exact_mod_cast ha)
    rw [term,leftover,fee,cost,cost,data,Int.cast_neg,Int.cast_natCast]
    field_simp
    ring
  constructor
  · rw [show (M:ℝ)*S-u = (M*S-phase M)+(E*M-(E*M-(phase M-u))) by ring]
    exact ((left_sum M).add h).congr_fun he
  · intro n
    rw [he]
    exact add_nonneg (left_col _ _).1 (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (by rw [data]; exact_mod_cast hn n) (by positivity)))

end
#print axioms E_bounds
#print axioms phase_bound
#print axioms original
end E68.Telescope
