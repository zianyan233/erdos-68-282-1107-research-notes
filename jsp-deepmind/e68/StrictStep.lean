import Tail
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/- 反例攻击 I：移位连乘积的严格贪心。不是把任意乘积当作原阶乘。 -/
namespace E68.Strict
noncomputable section
set_option maxHeartbeats 900000

structure St where
  A : ℕ
  y : ℝ

def d (s : St) : ℝ := 1 / (s.A:ℝ)
def b (s : St) : ℕ := ⌊1/s.y + d s⌋₊ + 1
def adv (s : St) : St :=
  ⟨s.A*b s, (b s:ℝ)*s.y - (b s:ℝ)/((b s:ℝ)-d s)⟩
def Good (s : St) : Prop := 16 ≤ s.A ∧ 0 < s.y ∧ 4 ≤ b s

theorem bounds {s : St} (hp : 0 < s.y) :
    (b s:ℝ)-1 ≤ 1/s.y + d s ∧ 1/s.y + d s < (b s:ℝ) := by
  have hd : 0 ≤ d s := by unfold d; positivity
  unfold b
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem d_bounds {s : St} (hs : Good s) :
    0 < d s ∧ d s ≤ 1/16 := by
  have hp : (16:ℝ) ≤ s.A := by exact_mod_cast hs.1
  unfold d
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) hp⟩

theorem small {s : St} (hs : Good s) : s.y ≤ 1 := by
  have hl := (bounds hs.2.1).1
  have hu := (d_bounds hs).2
  have hb : (4:ℝ) ≤ b s := by exact_mod_cast hs.2.2
  have h1 : 1 ≤ 1/s.y := by linarith
  simpa only [one_mul] using (le_div_iff₀ hs.2.1).mp h1

theorem growA {s : St} (hs : Good s) : s.A < (adv s).A := by
  change s.A < s.A*b s
  have := Nat.mul_le_mul_left s.A hs.2.2
  have := hs.1
  omega

theorem strict_bounds {s : St} (hs : Good s) :
    0 < (adv s).y ∧ (b s:ℝ)-1-1/8 < 1/(adv s).y := by
  let B := (b s:ℝ)
  let D := d s
  have hB : 4 ≤ B := by unfold B; exact_mod_cast hs.2.2
  have hD : D ≤ 1/16 := (d_bounds hs).2
  have hD' : 0 < D := (d_bounds hs).1
  have hb : 0 < B-D := by linarith
  have hb' : 0 < B-1-D := by linarith
  have hp : 0 < B := by linarith
  obtain ⟨hlo,hhi⟩ := bounds hs.2.1
  have hlo' : B-1-D ≤ 1/s.y := by unfold B D; linarith
  have hhi' : 1/s.y < B-D := by unfold B D; linarith
  have hy : 1/(B-D) < s.y := by
    rw [div_lt_iff₀ hb,mul_comm]; exact (div_lt_iff₀ hs.2.1).mp hhi'
  have hy' : s.y ≤ 1/(B-1-D) := by
    rw [le_div_iff₀ hb',mul_comm]; exact (le_div_iff₀ hs.2.1).mp hlo'
  have hpos : 0 < (adv s).y := by
    change 0 < B*s.y-B/(B-D)
    rw [sub_pos, ← mul_one_div B (B-D)]
    exact mul_lt_mul_of_pos_left hy hp
  have hu : (adv s).y ≤ B/((B-1-D)*(B-D)) := by
    change B*s.y-B/(B-D) ≤ _
    apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hy' hp.le) le_rfl) 
    field_simp
    linarith
  refine ⟨hpos,?_⟩
  apply lt_of_lt_of_le _ (one_div_le_one_div_of_le hpos hu)
  rw [one_div (B/((B-1-D)*(B-D))),inv_div,lt_div_iff₀ hp]
  change (B-1-1/8)*B < _
  nlinarith [mul_le_mul_of_nonneg_right hD hp.le,sq_nonneg D]

theorem next_b {s : St} (hs : Good s) : b s ≤ b (adv s)+1 := by
  obtain ⟨hp,hu⟩ := strict_bounds hs
  have hv := (bounds hp).2
  have hd : 0 ≤ d (adv s) := by unfold d; positivity
  have : (b s:ℝ)< b (adv s)+2 := by linarith
  have : b s < b (adv s)+2 := by exact_mod_cast this
  omega

theorem rebound {s : St} (hs : Good s) (h5s : 5 ≤ b s) (ht : b (adv s) < b s) :
    b s + 1 < b (adv (adv s)) := by
  have hb := next_b hs
  have he : b s = b (adv s)+1 := by omega
  have hg : Good (adv s) := by
    have ha := growA hs
    have hb4 := hs.2.2
    exact ⟨by have := hs.1; omega,(strict_bounds hs).1,by omega⟩
  have hp := (strict_bounds hg).1
  have hu := (strict_bounds hs).2
  rw [he,Nat.cast_succ] at hu
  have hb4 : (4:ℝ) ≤ b (adv s) := by exact_mod_cast hg.2.2
  have h1 : 0 < (b (adv s):ℝ)-1/8 := by linarith
  have h2 : (adv s).y < 1/((b (adv s):ℝ)-1/8) := by
    rw [lt_div_iff₀ h1,mul_comm]
    exact (lt_div_iff₀ hg.2.1).mp (by linarith)
  obtain ⟨hd,hdu⟩ := d_bounds hg
  have h3 : 1 ≤ (b (adv s):ℝ)/((b (adv s):ℝ)-d (adv s)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h4 : (adv (adv s)).y < 1/(8*(b (adv s):ℝ)-1) := by
    change (b (adv s):ℝ)*(adv s).y - (b (adv s):ℝ)/((b (adv s):ℝ)-d (adv s)) < _
    have h8 : (0:ℝ)<8*(b (adv s):ℝ)-1 := by linarith
    have hx : (b (adv s):ℝ)*(1/((b (adv s):ℝ)-1/8)) - 1 = 1/(8*(b (adv s):ℝ)-1) := by
      rw [mul_one_div, div_sub_one h1.ne', div_eq_div_iff h1.ne' h8.ne']
      ring
    linarith only [hx,h3,mul_lt_mul_of_pos_left h2 (by linarith : (0:ℝ)<b (adv s))]
  have h5 : 8*(b (adv s):ℝ)-1 < 1/(adv (adv s)).y := by
    rw [lt_div_iff₀ hp,mul_comm]
    exact (lt_div_iff₀ (by linarith : (0:ℝ)<8*(b (adv s):ℝ)-1)).mp h4
  have h6 := (bounds hp).2
  have h7 : 0 ≤ d (adv (adv s)) := by unfold d; positivity
  have h8 : (b (adv s):ℝ)+1+1 < b (adv (adv s)) := by linarith
  rw [he]
  exact_mod_cast h8
end
#print axioms strict_bounds
#print axioms next_b
#print axioms rebound
end E68.Strict
