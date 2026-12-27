import ShortGroup
/-! BS：将三尺度计数判据应用于原文 List 目标，解析估计均明示为有限输入。 -/
namespace Erdos1107.Short
noncomputable section
open Flex Flex.Mixed Finset
open scoped Classical ArithmeticFunction
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def wordBound (B Q M : ℕ) [NeZero B] : Prop :=
  let H : ℝ := Fintype.card (classes B Q)
  ∃ X Y Z T U d L : ℝ, 0 < Y ∧ Y ≤ X ∧ Y ≤ M ∧ 0 < d ∧ 0 < L ∧
    1+(Real.log X-Real.log Y) ≤ 3*L/3^200 ∧
    0 ≤ T ∧ T*T ≤ X ∧ 0 ≤ U ∧ U*Z ≤ X ∧
    cap (B*Q) (cls B Q) (fun u => Λ u) Z X (3^180/H) ∧
    cap (B*Q) (cls B Q) (fun _ => 1) T X (3^13*d/H) ∧
    cap (B*Q) (cls B Q) (fun u => Λ u) T X (3^13/H) ∧
    cap (B*Q) (cls B Q) (fun _ => 1) Z X (3^180*d/H) ∧
    cap (B*Q) (cls B Q) (fun _ => 1) U X (3.1*d/H) ∧
    cap (B*Q) (cls B Q) (fun u => Λ u) U X (36.1/H) ∧
    recipCap (B*Q) (fun u => Λ u) Z (0.0061*L) ∧
    recipCap (B*Q) (fun _ => 1) Z (0.0061*d*L) ∧
    ∀ g : classes B Q, ∃ W : Finset ℕ,
      (∀ m ∈ W, good (B*Q) m ∧ cls B Q m = g ∧ (m:ℝ) ≤ X) ∧
      0.249*X*d*L/H ≤ ∑ m ∈ W, Real.log m

theorem all_classes {B Q M : ℕ} [NeZero B] (hQ : 0 < Q) (hw : wordBound B Q M) :
    short_classes B Q M := by
  obtain ⟨X,Y,Z,T,U,d,L,hY,hXY,hm,hd,hL,hJ,hT,ht,hU,hu,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hw
  apply short_classes_of_cover hQ hm
  intro g
  obtain ⟨W,hW,hW'⟩ := h9 g
  exact short_coset W hY hXY hd hL hJ hT ht hU hu (fun _ _ => cls_mul)
    hW h1 h2 h3 h4 h5 h6 h7 h8 hW'

theorem original_of_bounds {n q K M : ℕ} (hq : 0 < q) (hn : 0 < n)
    (ht : threshold (4*q) ≤ n) (hK : 0 < K) (hd : K^3 ∣ n) (hx : 0 < M)
    (hw : ∀ B : ℕ, [NeZero B] → B ≤ budget (n/n.gcd (K^5)) → 9 ∣ B →
      wordBound B (K^5/n.gcd (K^5)) M)
    (hl : n^(3*q+1)*M^(8*q) ≤ (n.gcd (K^5))^(4*q))
    (hu : K^(6*q)*n ≤ n^q) : SumOfRPowerful 3 n := by
  apply split_window hq hn ht hK hd hx _ hl hu
  intro B hb hB h9
  let _ : NeZero B := ⟨hb.ne'⟩
  have hp := Nat.pow_pos (n := 5) hK
  have hQ : 0 < K^5/n.gcd (K^5) :=
    Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hn)
  exact all_classes hQ (hw B hB h9)

#print axioms all_classes
#print axioms original_of_bounds
end
end Erdos1107.Short
