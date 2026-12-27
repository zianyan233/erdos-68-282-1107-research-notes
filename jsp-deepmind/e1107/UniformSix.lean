import AllSix
import FlatSixth

/-! 合并有限首段与统一大系数窗，无系数例外。 -/
namespace Erdos1107
open Filter Flex
set_option exponentiation.threshold 1000
set_option maxRecDepth 4096

lemma sixth_prefix (M : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ m : ℕ, 0<m → m≤M → PositiveFour (m*H^6) := by
  induction M with
  | zero => filter_upwards with H m hm h;omega
  | succ M ih =>
    filter_upwards [ih,positive_sixth (Nat.succ_pos M)] with H h h' m hm hm'
    rcases Nat.lt_or_eq_of_le hm' with he|he
    · exact h m hm (by omega)
    exact he.symm ▸ h'

theorem positive_sixth_uniform : ∃ C : ℕ, 0<C ∧
    ∀ m H : ℕ, 0<m → C*m^6 ≤ H → PositiveFour (m*H^6) := by
  let M := (10^123*25^3)^2*(6^6)^(6^6)
  obtain ⟨A,hA⟩ := eventually_atTop.1 (sixth_prefix M)
  let C := A+10^581
  refine ⟨C,by unfold C;positivity,?_⟩
  intro m H hm hH
  rcases le_total m M with h|h
  · exact hA H ((Nat.le_add_right A _).trans
      ((Nat.le_mul_of_pos_right C (Nat.pow_pos hm)).trans hH)) m hm h
  exact Flat.sixth_flat hm h ((Nat.mul_le_mul_right _ (Nat.le_add_left _ A)).trans hH)

theorem sixth_uniform : ∃ C : ℕ, 0<C ∧
    ∀ m H : ℕ, C*m^6 ≤ H → SumOfRPowerful 3 (m*H^6) := by
  obtain ⟨C,hc,h⟩ := positive_sixth_uniform
  refine ⟨C,hc,?_⟩
  intro m H hH
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact ⟨[],by decide,by simp,by simp⟩
  exact positive_goal (h _ _ hm hH)

#print axioms sixth_prefix
#print axioms positive_sixth_uniform
#print axioms sixth_uniform
end Erdos1107
