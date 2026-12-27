import SlideBuild
import Mathlib.Data.Fintype.Pigeonhole
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1400000

theorem short {α : Type} [Fintype α] {L H A D : ℕ} (w : Fin L → α → ℚ)
    (hd : 0 < D) (hg : ∀ t x, ∃ g : ℕ, g ≤ A ∧ (D:ℚ)*w t x = g)
    (hb : (Fintype.card α * (H*A)+1)^L < (H+1)^(Fintype.card α)) :
    ∃ c : α → ℤ, c ≠ 0 ∧ (∀ x, |c x| ≤ H) ∧ ∀ t, (∑ x, (c x:ℚ)*w t x) = 0 := by
  classical
  choose g hA he using hg
  let val (y : α → Fin (H+1)) (t : Fin L) : ℕ := ∑ x, (y x).val * g t x
  have hval (y t) : val y t ≤ Fintype.card α * (H*A) := by
    apply le_trans _ (le_of_eq (show (∑ _ : α, H*A) = Fintype.card α*(H*A) by simp))
    exact sum_le_sum fun x _ => Nat.mul_le_mul (Nat.le_of_lt_succ (y x).isLt) (hA t x)
  let f : (α → Fin (H+1)) → (Fin L → Fin (Fintype.card α * (H*A)+1)) :=
    fun y t => ⟨val y t,Nat.lt_succ_of_le (hval y t)⟩
  obtain ⟨y,z,hne,hs⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hb)
  refine ⟨fun x => (y x).val - (↑(z x).val:ℤ),?_,?_,?_⟩
  · intro hh
    apply hne
    funext x
    have h : ((y x).val:ℤ)-(z x).val=0 := congrFun hh x
    exact Fin.ext (by omega)
  · intro x
    have := (y x).isLt
    have := (z x).isLt
    dsimp only;rw [abs_le];omega
  · intro t
    have ht : val y t = val z t := congrArg Fin.val (congrFun hs t)
    apply mul_left_cancel₀ (by exact_mod_cast hd.ne' : (D:ℚ) ≠ 0)
    rw [mul_zero,mul_sum]
    have hr (x : α) : (D:ℚ)*((↑((y x).val:ℤ)-(↑((z x).val:ℤ):ℚ))*w t x) =
        (↑(y x).val:ℚ)*g t x-(↑(z x).val:ℚ)*g t x := by
      rw [Int.cast_natCast,Int.cast_natCast,←he];ring
    simp only [Int.cast_sub,hr,sum_sub_distrib]
    rw [sub_eq_zero]
    unfold val at ht;exact_mod_cast ht

#print axioms short
end
end E68.Slide
