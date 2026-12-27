import RootCut
import RootHalf
namespace E68.Lane
open Finset E68.Vert PowerSeries
noncomputable section
set_option maxHeartbeats 1300000

theorem bridge {N Q : ℕ} {z : Row} {e : ℤ} {u v t w d : ℝ}
    (he : e ≠ 0) (ht : |(z N:ℝ)+e*u| ≤ t) (hw : |(e:ℝ)*v| ≤ w+d)
    (hd : (Q:ℤ) ∣ z N) (hn : z N ≠ 0) (h0 : 0 ≤ d) (h1 : 0 ≤ w) :
    (Q:ℝ) * (|v|-d) ≤ w * (|u|+t) := by
  have hq : (Q:ℝ) ≤ |(z N:ℝ)| := by
    obtain ⟨p,hp⟩ := hd
    have hp' : p ≠ 0 := by intro h;rw [h,mul_zero] at hp;exact hn hp
    rw [hp,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hp')
  have hu := abs_sub_le ((z N:ℝ)+e*u) 0 (e*u)
  rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg,abs_mul (e:ℝ)] at hu
  rw [abs_mul] at hw
  have he' : 1 ≤ |(e:ℝ)| := by exact_mod_cast Int.one_le_abs he
  have htt : 0 ≤ t := le_trans (abs_nonneg _) ht
  have hb : (Q:ℝ) ≤ |(e:ℝ)| * (|u|+t) := by
    rw [mul_add];linarith only [hu,hq,ht,le_mul_of_one_le_left htt he']
  by_cases h : |v| ≤ d
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h)).trans
      (mul_nonneg h1 (by positivity))
  calc
    _ ≤ |(e:ℝ)| * (|u|+t) * (|v|-d) := mul_le_mul_of_nonneg_right hb (by linarith)
    _ = |(e:ℝ)| * (|v|-d) * (|u|+t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [mul_sub];linarith only [hw,le_mul_of_one_le_left h0 he']) (by positivity)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {H : ι → ℕ}
    {A : Deck ι} {a : ι → ℤ} {z : Row} {F Z : Ser} {D E : ℝ} {i : ι} {N Q : ℕ}

theorem quant (ha0 : a i ≠ 0) (hu : Undo F Z) (ha : Small H a) (hi : ∀ j, a j ≠ 0 → j ≤ i)
    (he : ∀ n, mass n (signal F D A z a) ≤ E) (hg : value (signal F D A z a) 0)
    (hd : (Q:ℤ) ∣ z N) (hn : z N ≠ 0) (hw : z (N+1) = 0) :
    (Q:ℝ) * (|matrix F Z D A (N+1) i| - below H (matrix F Z D A) i (N+1)) ≤
      E/2 * expense Z (N+1) * (|matrix F Z D A N i| + noise H F Z D (E/2) A i N) := by
  have h := past hu ha hi (root_pick hg he)
  have hx := h (N+1)
  rw [hw,Int.cast_zero,zero_add] at hx
  have h0 : 0 ≤ E := (nn 0 _).trans (he 0)
  exact bridge ha0 (h N) hx hd hn (by unfold below;positivity) (by unfold expense;positivity)

#print axioms bridge
#print axioms quant
end
end E68.Lane
