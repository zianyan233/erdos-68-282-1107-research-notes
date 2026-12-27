import MirrorBase

namespace E68.Mirror
open E68.Differences E68.Hyper
noncomputable section
set_option maxHeartbeats 950000

def bad (h : ℝ) (n : ℕ) : Prop :=
  r 1 n < Int.fract (n.factorial*h) ∧ Int.fract (n.factorial*h) < 1 - r 1 n

open Classical in
def gap (h : ℝ) (t : ℕ) := if bad h (t+2) then δ (t+2) else 0

theorem fr_pair {x : ℝ} (hx : Int.fract x < 1/2) (y : ℝ) :
    Int.fract (x+y) + Int.fract (x-y) - 2*Int.fract x =
      if Int.fract x < Int.fract y ∧ Int.fract y < 1 - Int.fract x then 1 else 0 := by
  rw [← Int.fract_fract_add_fract,← Int.fract_fract_sub_fract]
  have hx' := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have hy' := Int.fract_lt_one y
  by_cases hb : Int.fract x < Int.fract y
  · have hd : Int.fract (Int.fract x - Int.fract y) = Int.fract x - Int.fract y + 1 := by
      rw [← Int.fract_add_one (Int.fract x - Int.fract y)]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    rw [hd]
    by_cases hc : Int.fract y < 1 - Int.fract x
    · rw [ite_eq_left ⟨hb,hc⟩,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
      ring
    · rw [ite_eq_right (fun h => hc h.2),← Int.fract_sub_one (Int.fract x + Int.fract y),
        Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
      ring
  · rw [ite_eq_right (fun h => hb h.1),Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      (Int.fract_eq_self (a:=Int.fract x - Int.fract y)).mpr ⟨by linarith,by linarith⟩]
    ring

theorem gap_eq (h : ℝ) (t : ℕ) :
    col (X+h) t + col (X-h) t - 2*col X t = gap h t := by
  have hn : 2 ≤ t+2 := by omega
  have he := fr_pair (show Int.fract ((t+2).factorial*X) < 1/2 by
    rw [fractX hn]; exact ρhalf hn) ((t+2).factorial*h)
  rw [fractX hn] at he
  simp only [col,mul_add,mul_sub,fractX hn]
  rw [←mul_add,mul_left_comm (2:ℝ) (δ _),←mul_sub,he]
  unfold gap bad
  split <;> simp_all

theorem gap_nn (h : ℝ) (t : ℕ) : 0 ≤ gap h t := by
  unfold gap;split
  · exact (δpos (by omega)).le
  · exact le_rfl

theorem gap_sum (h : ℝ) :
    HasSum (gap h) (2*S - F (X+h) - F (X-h)) := by
  have hs := ((colsum (X+h)).hasSum.add (colsum (X-h)).hasSum).sub
    ((colsum X).hasSum.mul_left 2)
  have hz := FX
  unfold F at hz ⊢
  convert hs.congr_fun (fun t => (gap_eq h t).symm) using 1
  linarith

theorem mirror (h : ℝ) : F (X+h) + F (X-h) ≤ 2*S := by
  have hp : 0 ≤ ∑' i, gap h i := tsum_nonneg (gap_nn h)
  rw [(gap_sum h).tsum_eq] at hp
  linarith

theorem mirror_iff (h : ℝ) :
    F (X+h) + F (X-h) = 2*S ↔ ∀ n, 2 ≤ n → ¬ bad h n := by
  constructor
  · intro he n hn hb
    have ht : 0 < gap h (n-2) := by
      unfold gap; rw [Nat.sub_add_cancel hn,ite_eq_left hb]; exact δpos hn
    have hx := (gap_sum h).summable.tsum_pos (gap_nn h) _ ht
    rw [(gap_sum h).tsum_eq] at hx
    linarith
  · intro he
    have hx := (gap_sum h).tsum_eq
    have hg : gap h = fun _ => 0 := by
      funext t;unfold gap;rw [ite_eq_right (he _ (by omega))]
    rw [hg,tsum_zero] at hx
    linarith

theorem twice_X : F (2*X) = 2*S := by
  have hg := (mirror_iff X).mpr (by
    intro n hn; unfold bad; rw [fractX hn];simp)
  have hz : F 0 = 0 := by simp [F,col]
  rw [sub_self,hz,add_zero,←two_mul] at hg
  exact hg

#print axioms gap_sum
#print axioms mirror
#print axioms mirror_iff
#print axioms twice_X
end
end E68.Mirror
