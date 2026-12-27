import Block
namespace Erdos1107.Cost
open Nat Finset
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private lemma polyconst :
    (3/2:ℚ)^805*(7/4:ℚ)^323*(31/16:ℚ)^62 ≤ (3:ℚ)^499 := by
  rw [div_pow,div_pow,div_pow,_root_.div_mul_div_comm,_root_.div_mul_div_comm,
      div_le_iff₀ (by positivity)]
  exact_mod_cast (show (3:ℕ)^805*7^323*31^62 ≤ 3^499*(2^805*4^323*16^62) by decide)

/-- 适用于所有 r，可取 t=⌈r/500⌉ 及 j=500t−r。 -/
theorem sparse {r t j : ℕ} (hr : 0<r) (he : r+j=500*t) :
    ((hits r).card : ℚ)*3^t ≤ 8*3^j*(61/10:ℚ)^r := by
  let F := top r/6^r+1
  let P := (3/2:ℚ)^805*(7/4:ℚ)^323*(31/16:ℚ)^62
  have h := raw_count (t:=t) hr (by omega)
  have u : ((hits r).card : ℚ) ≤ (eligible r (805*t) (323*t) (62*t) F).card :=
    by exact_mod_cast h
  have v := u.trans (estimate r (805*t) (323*t) (62*t) F)
  have w := v.trans (mul_le_mul_of_nonneg_left (f_bound r) (by positivity))
  have a : P^t*3^t ≤ (3:ℚ)^j*3^r := by
    rw [← mul_pow,← pow_add,add_comm j r,he,pow_mul]
    apply pow_le_pow_left₀
    · unfold P; positivity
    rw [show (500:ℕ)=499+1 by decide, _root_.pow_succ]
    exact mul_le_mul_of_nonneg_right polyconst (by norm_num)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right w (by positivity : (0:ℚ) ≤ 3^t)
    _ = 8*(P^t*3^t)*(61/30:ℚ)^r := by
      rw [show (61/30:ℚ)=2*(61/60) by norm_num, mul_pow 2 (61/60:ℚ)]
      unfold P
      rw [mul_pow _ ((31/16:ℚ)^62),mul_pow _ ((7/4:ℚ)^323),
        pow_mul (3/2:ℚ),pow_mul (7/4:ℚ),pow_mul (31/16:ℚ),pow_add]
      ring
    _ ≤ 8*(3^j*3^r)*(61/30:ℚ)^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) (by positivity)
    _ = _ := by
      rw [show (61/10:ℚ)=3*(61/30) by norm_num,mul_pow 3 (61/30:ℚ)]
      ring

theorem sparse_all {r : ℕ} (hr : 0<r) :
    ((hits r).card : ℚ) * 3^((r+499)/500) ≤ 8 * 3^499 * (61/10:ℚ)^r := by
  let t := (r+499)/500
  have h : r ≤ 500*t := by unfold t; omega
  have g : 500*t-r ≤ 499 := by unfold t; omega
  exact (sparse hr (Nat.add_sub_of_le h)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3) g)
        (by norm_num)) (by positivity))

#print axioms sparse
#print axioms sparse_all
end Erdos1107.Cost
