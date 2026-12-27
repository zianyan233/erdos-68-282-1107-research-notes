import TransShift
import TelError

namespace E68.Mirror
open E68.Differences E68.Transfer E68.Stair E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1050000

def X : ℝ := r 1 1
def δ (n : ℕ) : ℝ := 1/(d n:ℝ) - ((n:ℝ)+1)/(d (n+1):ℝ)
def col (x : ℝ) (t : ℕ) : ℝ :=
  δ (t+2) * Int.fract ((t+2).factorial*x)
def F (x : ℝ) : ℝ := 2*x - ∑' t, col x t
def J (x : ℝ) : ℝ := F x - x

theorem X_e : X = Real.exp 1 - 2 := by
  have he := (hasSum_nat_add_iff' 2).mpr E68.Telescope.E_sum
  have he' : (∑ n ∈ range 2,1/(n.factorial:ℝ)) = 2 := by norm_num [sum_range_succ]
  rw [he',E68.Telescope.E_eq] at he
  rw [X, r_eq (by decide),← he.tsum_eq]
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,layer]
  apply tsum_congr
  intro n
  rw [show 1+(n+1)=n+2 by omega]

theorem ρpos (n : ℕ) : 0 < r 1 n := r_posdif (by decide : 1 ≤ 1) 0 n

theorem ρlt (n : ℕ) : (n:ℝ) * r 1 n < 1 := by
  have ha : 0 < r 1 n - r 1 (n+1) := r_posdif (by decide : 1 ≤ 1) 1 n
  linarith [r_step n]

theorem ρhalf {n : ℕ} (hn : 2 ≤ n) : r 1 n < 1/2 := by
  have hc : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith [ρlt n,mul_le_mul_of_nonneg_right hc (ρpos n).le]

theorem fractX {n : ℕ} (hn : 2 ≤ n) : Int.fract (n.factorial*X) = r 1 n := by
  have hi := Ufac 1 (n-1)
  have hs := rshift 1 (n-1)
  rw [show 1+(n-1)=n by omega,Nat.factorial_one,mul_one] at hi
  rw [show 1+(n-1)=n by omega,hi] at hs
  refine Int.fract_eq_iff.mpr ⟨(ρpos _).le,by linarith [ρhalf hn],↑(Z 1 (n-1)),?_⟩
  rw [X,hs,Int.cast_natCast]; ring

theorem δval {n : ℕ} (hn : 2 ≤ n) : δ n = n/((d n:ℝ)*d (n+1)) := by
  have h0 := dr hn
  have h1 := dr (show 2 ≤ n+1 by omega)
  unfold δ
  field_simp
  simp only [d,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem δpos {n : ℕ} (hn : 2 ≤ n) : 0 < δ n := by
  rw [δval hn]
  have h0 := dr hn
  have h1 := dr (show 2 ≤ n+1 by omega)
  have h2 : 0 < n := by omega
  positivity

theorem dsum : HasSum (fun t : ℕ => 1/(d (t+2):ℝ)) S := by
  simpa only [d,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one] using
    (show HasSum (fun t : ℕ => 1/((t+2).factorial-1:ℝ)) S from originalSummable.hasSum)

theorem δsum : Summable (fun t => δ (t+2)) := by
  apply dsum.summable.of_nonneg_of_le (fun t => (δpos (by omega)).le)
  intro t; unfold δ
  exact sub_le_self _ (by positivity)

theorem colsum (x : ℝ) : Summable (col x) := by
  apply δsum.of_nonneg_of_le
  · intro t; exact mul_nonneg (δpos (by omega)).le (Int.fract_nonneg _)
  · intro t;exact mul_le_of_le_one_right (δpos (by omega)).le (Int.fract_lt_one _).le

theorem FX : F X = S := by
  let v := fun t : ℕ => r 1 (t+2)/(d (t+2):ℝ)
  let w := fun t : ℕ => 1/(d (t+2):ℝ)
  have hv : Summable v := by
    apply dsum.summable.of_nonneg_of_le
    · intro t; exact div_nonneg (ρpos _).le (dr (by omega)).le
    · intro t;exact div_le_div_of_nonneg_right (by linarith [ρhalf (by omega : 2 ≤ t+2)])
        (dr (by omega)).le
  have hw : HasSum w S := dsum
  have hx (t : ℕ) : col X t = v t - v (t+1) - w (t+1) := by
    simp only [col,v,w,show t+1+2=t+2+1 by omega,fractX (show 2 ≤ t+2 by omega),δ]
    rw [eq_sub_iff_add_eq.mpr (r_step (t+2))]
    ring
  have hc := hv.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hv.hasSum)
  have hf := hc.sub ((hasSum_nat_add_iff' 1).mpr hw)
  have hz := (hf.congr_fun hx).tsum_eq
  rw [F,hz,sum_range_one,sum_range_one]
  have ht : v 0 = r 1 2 := by norm_num [v,d,Nat.factorial]
  have ht' : w 0 = 1 := by norm_num [w,d,Nat.factorial]
  rw [ht,ht',X]
  have h := r_step 1
  norm_num at h
  linarith

#print axioms X_e
#print axioms fractX
#print axioms δval
#print axioms FX
end
end E68.Mirror
