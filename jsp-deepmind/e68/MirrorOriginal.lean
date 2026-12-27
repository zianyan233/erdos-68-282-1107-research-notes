import MirrorJump
import MirrorMesh

namespace E68.Mirror
open E68.Differences E68.Transfer E68.Stair E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem Jrat (w : ℚ) : ∃ j : ℚ, (j:ℝ) = J w := by
  let z := fun t : ℕ =>
    (1/(d (t+2):ℚ) - ((t+2:ℕ)+1:ℚ)/d (t+2+1)) *
      ((t+2).factorial*w - (⌊((t+2).factorial:ℝ)*(w:ℝ)⌋:ℚ))
  have hz (t : ℕ) : (z t:ℝ) = col w t := by
    unfold z col δ
    rw [Int.fract]
    push_cast
    rfl
  have ha (t : ℕ) (ht : t ∉ range w.den) : col w t = 0 := by
    rw [mem_range] at ht
    obtain ⟨k,hk⟩ := (Nat.dvd_factorial w.den_pos (by omega : w.den ≤ t+2))
    simp only [col]
    have h1 : (↑(t+2).factorial:ℝ)*w = (↑((k:ℤ)*w.num:ℤ):ℝ) := by
      rw [hk,Nat.cast_mul,mul_comm (w.den:ℝ),mul_assoc,E68.Transfer.clear];push_cast;rfl
    rw [h1,Int.fract_intCast,mul_zero]
  refine ⟨2*w-(∑ i ∈ range w.den,z i)-w,?_⟩
  rw [J,F,tsum_eq_sum ha]
  push_cast
  simp only [hz]

theorem obstruction {q j : ℚ} {w : ℝ}
    (hq : (q:ℝ) = ∑' t : ℕ, 1 / (((t+2).factorial:ℝ)-1))
    (hj : (j:ℝ) = J w)
    {n h : ℕ} (hn : 2 ≤ n) (hw : n.factorial*|w-X| ≤ 1)
    (hh : 4*(q.den*j.den) ≤ h.factorial) :
    n.factorial*d n ≤ 4*(q.den*j.den)*(2*h+1)*4^h*h.factorial := by
  change (q:ℝ) = S at hq
  let D := q.den*j.den
  let y := (q:ℝ)+1-(j:ℝ)
  have he : ∃ z : ℤ, (D:ℝ)*y = z := by
    refine ⟨(j.den:ℤ)*q.num+D-(q.den:ℤ)*j.num,?_⟩
    rw [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_mul,←E68.Transfer.clear q,
      ←E68.Transfer.clear j]
    simp only [D,y,Int.cast_natCast,Nat.cast_mul,Int.cast_mul];ring
  have ha := e_mesh (Nat.mul_pos q.den_pos j.den_pos) he hh
  have hs := contact hn hw
  rw [show X+(w-X) = w by ring] at hs
  have hi : y-r 1 0 = -(J w-J X) := by
    have hr := r_step 0
    norm_num at hr
    dsimp only [y]
    rw [hq,hj]
    unfold J X
    linarith [show F (r 1 1) = S from FX]
  rw [hi,abs_neg] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hc := dr hn
  have h1 : (n.factorial:ℝ)*d n ≤ 4*D*(2*h+1:ℝ)*4^h*h.factorial := by
    field_simp at hb
    dsimp only [D] at *
    linarith
  exact_mod_cast h1

#print axioms Jrat
#print axioms obstruction
end
end E68.Mirror
