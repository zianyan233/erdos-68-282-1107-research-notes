import QuadSign
import DiffIff

namespace E68.Stair
open E68.Quad E68.Differences
noncomputable section
set_option maxHeartbeats 1000000

def weight (i : ℕ) : ℝ := (1 - i*c i)/((i:ℝ)+1)

theorem dlarge {i : ℕ} (hi : 5 ≤ i) : i*(i+3) ≤ d i := by
  have he : i*(i+3)+1 ≤ i.factorial := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [Nat.factorial_succ]
      nlinarith only [Nat.mul_le_mul_left (i+1) ih,hi,
        show 0 ≤ i^3 by positivity,show 0 ≤ i^2 by positivity]
  unfold d;omega

theorem dr {i : ℕ} (hi : 2 ≤ i) : 0 < (d i:ℝ) := by exact_mod_cast dpos hi

theorem cTail (i : ℕ) : c i = (d i:ℝ)*resid i 0 := by
  simp only [c,d,Nat.cast_sub (Nat.factorial_pos i),Nat.cast_one]

theorem cpos {i : ℕ} (hi : 2 ≤ i) : 0 < c i := by
  rw [cTail]
  exact mul_pos (dr hi) (res_le (by omega : 1 ≤ i) 0).1

theorem transfer {i : ℕ} (hi : 2 ≤ i) :
    ((d (i+1):ℝ)/(d i:ℝ))*c i = 1 + c (i+1) := by
  have he : resid i 0 = 1/(d (i+1):ℝ) + resid (i+1) 0 := by
    rw [res_init,res_init,(shifted (by omega : 1 ≤ i)).tsum_eq_zero_add]
    congr 1
    · simp [d,Nat.cast_sub (Nat.factorial_pos (i+1))]
    · apply tsum_congr
      intro t; rw [show i+(t+1+1)=i+1+(t+1) by omega]
  have h1 := dr hi
  have h2 := dr (by omega : 2 ≤ i+1)
  rw [cTail,cTail,he]
  field_simp

theorem recurrence {i : ℕ} (hi : 2 ≤ i) :
    ((i:ℝ)+1+i/(d i:ℝ))*c i = 1 + c (i+1) := by
  rw [← transfer hi]
  have h1 := dr hi
  congr 1
  field_simp
  simp only [d,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem perturb {i : ℕ} (hi : 5 ≤ i) : (i:ℝ)/(d i:ℝ) ≤ 1/(i+3) := by
  rw [div_le_div_iff₀ (dr (by omega)) (by positivity),one_mul]
  exact_mod_cast dlarge hi

theorem cLow {i : ℕ} (hi : 5 ≤ i) : 1/((i:ℝ)+1) < c i := by
  have hc : 1 < ((i:ℝ)+3)*c (i+1) := by
    have h0 : (↑(i+1:ℕ):ℝ)/(d (i+1):ℝ) ≤ 1 :=
      (perturb (by omega)).trans (by rw [div_le_iff₀ (by positivity)]
                                     linarith [Nat.cast_nonneg (α:=ℝ) (i+1)])
    have hr := recurrence (by omega : 2 ≤ i+1)
    have h1 := mul_le_mul_of_nonneg_right h0 (cpos (by omega : 2 ≤ i+1)).le
    rw [Nat.cast_add,Nat.cast_one] at h1 hr
    nlinarith only [hr,h1,cpos (by omega : 2 ≤ i+1+1)]
  have hp := (perturb hi).trans_lt ((div_lt_iff₀ (by positivity : 0 < (i:ℝ)+3)).mpr
    (by rw [mul_comm];exact hc))
  have hl : (i:ℝ)/(d i:ℝ) * c i < c (i+1) := by
    by_cases h : c i < 1
    · exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h.le) hp
    · have h1 : (i:ℝ) ≥ 5 := by exact_mod_cast hi
      nlinarith [recurrence (by omega : 2 ≤ i)]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [recurrence (by omega : 2 ≤ i),hl]

theorem cHigh {i : ℕ} (hi : 100 ≤ i) : (i:ℝ)*c i < 1 := by
  have hm : 0 < c i - c (i+1) := positive (i:=i) (h:=1) (by omega)
    (by nlinarith : 64*1 ≤ (i+1)*(i+1))
  have h0 : 0 ≤ (i:ℝ)/(d i:ℝ)*c i :=
    mul_nonneg (by positivity) (cpos (by omega)).le
  linarith only [recurrence (by omega : 2 ≤ i),hm,h0]

theorem w_bound {i : ℕ} (hi : 100 ≤ i) :
    0 ≤ weight i ∧ weight i * ((i:ℝ)+10) ≤ 4/(i:ℝ)^2 := by
  have h1 : (100:ℝ) ≤ i := by exact_mod_cast hi
  have hu := cHigh hi
  have h2 : c i < 1/(i:ℝ) := (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have h3 := cLow (by omega : 5 ≤ i+1)
  push_cast at h3
  have h4 : 1 / (i:ℝ) - 1/(i+1+1) ≤ 2/(i:ℝ)^2 := by
    field_simp
    linarith
  have h5 : (i:ℝ)/(d i:ℝ)*c i ≤ 1/(i:ℝ)^2 := by
    apply le_trans (mul_le_mul (perturb (by omega : 5 ≤ i)) h2.le
      (cpos (by omega)).le (by positivity))
    field_simp
    linarith
  have h6 : 1-(i:ℝ)*c i ≤ 3/(i:ℝ)^2 := by
    rw [show (3:ℝ)/(i:ℝ)^2 = 2/(i:ℝ)^2+1/(i:ℝ)^2 by ring]
    linarith only [recurrence (by omega : 2 ≤ i),h2,h3,h4,h5]
  unfold weight
  refine ⟨div_nonneg (by linarith) (by positivity),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h6 (by positivity)) (by positivity))
  field_simp
  linarith

end
#print axioms transfer
#print axioms cLow
#print axioms cHigh
#print axioms w_bound
end E68.Stair
