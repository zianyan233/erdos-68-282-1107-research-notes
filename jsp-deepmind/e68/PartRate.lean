import PartInsert

namespace E68.Part
open Finset
noncomputable section
set_option maxHeartbeats 1250000

def U (h : ℕ) : ℚ := (h.factorial:ℚ)*(2/((h:ℚ)+2))^h

theorem three (x : ℚ) (hx : 0 ≤ x) (h : ℕ) :
    1+h*x+(h:ℚ)*(h-1)*x^2/2 ≤ (1+x)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ (1+x) h,Nat.cast_add,Nat.cast_one]
    have hp : 0 ≤ (h:ℚ)*(h-1) := by
      rcases h with _|h
      · simp
      · push_cast;ring_nf;positivity
    have hh := mul_le_mul_of_nonneg_right ih (by positivity : (0:ℚ) ≤ 1+x)
    linarith only [hh,mul_nonneg hp (by positivity : (0:ℚ) ≤ x^3)]

theorem step_rate (h : ℕ) : 5*U (h+1) ≤ 4*U h := by
  have hh : 10*((h:ℚ)+1)/(h+3) ≤ 4*(1+1/((h:ℚ)+2))^h := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (three (1/((h:ℚ)+2)) (by positivity) h)
      (by norm_num : (0:ℚ) ≤ 4))
    field_simp
    linarith [sq_nonneg (h:ℚ),Nat.cast_nonneg (α:=ℚ) h]
  have hx := mul_le_mul_of_nonneg_right hh (by positivity :
    (0:ℚ) ≤ (h.factorial:ℚ)*(2/((h:ℚ)+3))^h)
  have he : (1+1/((h:ℚ)+2))*(2/(h+3)) = 2/(h+2) := by field_simp;ring
  have he' := congrArg (fun x : ℚ => x^h) he
  rw [mul_pow] at he'
  rw [U,U,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,
    show (h:ℚ)+1+2=h+3 by ring,← he']
  exact (show _ = 10*((h:ℚ)+1)/(h+3) * (h.factorial*(2/(h+3))^h) by ring).le.trans
    (hx.trans_eq (by ring))

theorem int_tail (d t : ℕ) :
    ∑ j ∈ range t, U (d+j) ≤ 5*U d - 5*U (d+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    linarith only [ih,step_rate (d+t)]

theorem upper {k h : ℕ} (hh : h ≤ k) : cost k h ≤ U h := by
  unfold cost U
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (rate_nn _ _)
  have hj : (h:ℚ) ≤ k := by exact_mod_cast hh
  have hp : 1/((k:ℚ)+2) ≤ 1/((h:ℚ)+2) := by
    apply one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [rate,show 2/((h:ℚ)+2)=1/(h+2)+1/(h+2) by ring];push_cast;split <;> linarith [show (0:ℚ) ≤ 1/(h+2) by positivity]

def startB (j : ℕ) : ℚ := (j+2).factorial*(1/(14:ℚ)+1/((j:ℚ)+4))^(j+2)

theorem upper_start {l : ℕ} (hl : 11 ≤ l) (j : ℕ) : cost (l+1) (j+2) ≤ startB j := by
  unfold cost startB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (rate_nn _ _)
  have hp : 1/((l:ℚ)+3) ≤ 1/14 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [show (11:ℚ) ≤ l by exact_mod_cast hl]
  rw [rate];push_cast
  rw [show (l:ℚ)+1+2=l+3 by ring,show (j:ℚ)+2+2=j+4 by ring]
  split <;> linarith [show (0:ℚ) ≤ 1/(j+4) by positivity]

theorem bound_large {l : ℕ} (hl : 11 ≤ l) :
    C l ≤ (∑ j ∈ range 11, startB j)+5*U 13 := by
  rw [C,show range l=range (11+(l-11)) by rw [Nat.add_sub_of_le hl], sum_range_add]
  apply add_le_add (sum_le_sum fun i _ => upper_start hl i)
  calc
    _ ≤ ∑ j ∈ range (l-11), U (13+j) := by
      apply sum_le_sum
      intro j hj
      rw [show 11+j+2=13+j by omega]
      exact upper (by have := mem_range.mp hj;omega)
    _ ≤ _ := (int_tail _ _).trans (sub_le_self _ (by unfold U;positivity))

end
#print axioms step_rate
#print axioms bound_large
end E68.Part
