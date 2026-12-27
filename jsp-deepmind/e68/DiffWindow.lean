import DiffGreedy
import DiffLayers

namespace E68.Differences
open Nat Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1000000

def part (m b k : ℕ) : ℝ :=
  endpt k m (order m) (rest k m (order m) (m^2) (b*W m))

def P (m b : ℕ) : ℝ := ∑ j ∈ range (depth m), part m b (j+1)

theorem layers_window {m b : ℕ} (hm : 65536 ≤ m) (hb : b ≤ 2*jump m)
    {t : ℕ} (ht : t ≤ depth m) :
    ∃ z : ℤ, ∃ e : ℝ, ((b*W m:ℕ):ℝ) * (∑ j ∈ range t, layer (j+1) m) =
        z + (∑ j ∈ range t, part m b (j+1)) + e ∧ 0 ≤ e ∧
        e ≤ t*((m:ℝ)^2*toll (order m)) +
          4 * ∑ j ∈ range t, (1 / ((m:ℝ)+1))^(j+1) := by
  obtain ⟨hh, hmh, he, _⟩ := stat hm
  induction t with
  | zero => exact ⟨0,0,by simp,le_rfl,by simp⟩
  | succ t ih =>
    obtain ⟨z,e,hz,h0,h1⟩ := ih (by omega)
    have hk : 1 ≤ t+1 := Nat.succ_pos t
    obtain ⟨hl,w,u,hw,hu,hv⟩ := greedy hk ht hmh hh he (enough hm hb hk)
    obtain ⟨ha,hc⟩ := endpt_bound hk hl
    let v : ℝ := (rest (t+1) m (order m) (m^2) (b * W m):ℝ)*layer (t+1) m
    change 0 ≤ v - part m b (t+1) at ha
    change v - part m b (t+1) ≤ _ at hc
    change _ = (w:ℝ)+u+v at hw
    refine ⟨z+w, e+u+(v-part m b (t+1)),?_, by positivity, ?_⟩
    · rw [sum_range_succ, sum_range_succ, mul_add,hz,hw,Int.cast_add]
      ring
    · rw [Nat.cast_succ,sum_range_succ]
      rw [Nat.cast_pow] at hv
      linarith only [h1,hv,hc]

theorem total_toll {m : ℕ} (hm : 65536 ≤ m) :
    (depth m:ℝ)*((m:ℝ)^2*toll (order m)) ≤ 1/((m:ℝ)+1) := by
  obtain ⟨_,hmo,_,hs⟩ := stat hm
  have hn : depth m * m^2 * (4*order m) * (m+1) ≤ m^8 := by
    have h0 : depth m ≤ m := by unfold depth; omega
    calc
      _ ≤ m*m^2*m*m^2 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h0)
          (by omega)) (by nlinarith)
      _ = m^6 := by ring
      _ ≤ m^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hr : (depth m:ℝ) * (m:ℝ)^2 * (4*order m) * ((m:ℝ)+1) ≤ (m:ℝ)^8 := by
    exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  unfold toll
  apply le_trans _ hs
  convert mul_le_mul_of_nonneg_right hr
    (show (0:ℝ) ≤ (39/40)^(order m) by positivity) using 1
  ring

theorem geometric {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (∑ j ∈ range t, (1/((m:ℝ)+1))^(j+1)) ≤ 2/((m:ℝ)+1) := by
  have h : (1:ℝ) / ((m:ℝ)+1) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := hg.mul_left (1/((m:ℝ)+1))
  apply le_trans _ ((hu.summable.sum_le_tsum (range t) (fun i _ => by positivity)).trans ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [_root_.pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
  · rw [hu.tsum_eq]; norm_num; ring_nf; exact le_rfl

theorem total_left {m b : ℕ} (hm : 65536 ≤ m) (hb : b ≤ 2*jump m) :
    ((b*W m:ℕ):ℝ) * resid m (depth m) ≤ 2/((m:ℝ)+1) := by
  have hp : ((b*W m:ℕ):ℝ) * ((m:ℝ)+1) ≤ ((m+1).factorial:ℝ)^(depth m) := by
    exact_mod_cast (Nat.mul_le_mul_left (b*W m)
      (Nat.self_le_factorial (m+1))).trans (cost hm hb)
  apply le_trans (mul_le_mul_of_nonneg_left (res_le (by omega : 1 ≤ m) (depth m)).2
    (Nat.cast_nonneg (α:=ℝ) (b*W m)))
  field_simp
  linarith only [hp]

/-- G3 的显式版本。一切落窗误差都为正，不把这个结论当成反证。 -/
theorem window {m b : ℕ} (hm : 65536 ≤ m) (h0 : 1 ≤ b) (hb : b ≤ 2*jump m) :
    ∃ z : ℤ, 0 < ((b*W m:ℕ):ℝ)*S - z - P m b ∧
      ((b*W m:ℕ):ℝ)*S - z - P m b ≤ 11/((m:ℝ)+1) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨z,hz⟩ := clear_initial hm1 b
  obtain ⟨w,e,hw,he,hu⟩ := layers_window hm hb (le_refl (depth m))
  rw [res_split hm1 (depth m),mul_add,hw] at hz
  have hp : 0 < ((b*W m:ℕ):ℝ) * resid m (depth m) :=
    mul_pos (by exact_mod_cast Nat.mul_pos h0 (Wpos m)) (res_le hm1 _).1
  refine ⟨z+w,?_⟩
  unfold P
  rw [hz, Int.cast_add]
  constructor
  · linarith only [he,hp]
  · rw [show (11:ℝ)/((m:ℝ)+1) =
      1/((m:ℝ)+1) + 4*(2/((m:ℝ)+1)) + 2/((m:ℝ)+1) by ring]
    linarith only [hu,total_toll hm,geometric hm1 (depth m), total_left hm hb]

end
#print axioms layers_window
#print axioms window
end E68.Differences
