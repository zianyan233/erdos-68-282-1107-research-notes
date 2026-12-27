import MixedTwist

/- Conditional transfer, not an unconditional proof of the prime estimate or Erdős 1107. -/
namespace Erdos1107.Flex.Mixed
open Nat Filter Finset

/-- Input supplied on paper by the least prime in a coset estimate.
    Here w absorbs constants and logarithms. -/
def CosetInput (q : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ w : ℕ, 0 < w ∧ w^(16*q) ≤ n ∧
    ∀ b Q : ℕ, 0 < b → b ≤ n → 9 ∣ b → 0 < Q → Q ≤ n →
      short_classes b Q ((b * 3^Q.primeFactors.card)^2 * w)

private theorem absorb {m Q b : ℕ} (hm : 0 < m) (hQ : 0 < Q) (hb : b ≤ budget m) :
    (b * 3^Q.primeFactors.card)^2 ≤ budget (m*Q)^4 := by
  have hp := Nat.mul_pos hm hQ
  have c (x : ℕ) (hx : x ∣ m*Q) : x.primeFactors.card ≤ (m*Q).primeFactors.card := by
    apply card_le_card
    intro p hd
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hd
    exact mem_primeFactors.mpr ⟨pp,pd.trans hx,hp.ne'⟩
  have a : b ≤ budget (m*Q) := hb.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 10 (Nat.succ_le_succ (Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_right (by decide) (c m (dvd_mul_right m Q)))))) _)
  have d : 3^Q.primeFactors.card ≤ budget (m*Q) := by
    apply le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 6) Q.primeFactors.card)
    apply le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 6) (c Q (dvd_mul_left Q m)))
    apply le_trans _ (Nat.le_self_pow (by decide : 40≠0) (10*(8*6^(m*Q).primeFactors.card+1)))
    omega
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul a d) 2).trans (by ring_nf; exact le_rfl)

set_option maxHeartbeats 800000 in
theorem artin_window (q : ℕ) (hq : 0<q) (input : CosetInput q) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, 0<K → K^3 ∣ n →
    n^(3*q+2) ≤ (n.gcd (K^5))^(4*q) → K^(6*q)*n ≤ n^q → SumOfRPowerful 3 n := by
  filter_upwards [input, eventually_ge_atTop (threshold (4*q)), eventually_ge_atTop 1]
    with n hi ht hn
  obtain ⟨w, hw, hw0, hc⟩ := hi
  intro K hK hd hl hu
  let G := n.gcd (K^5)
  let m := n/G
  let Q := K^5/G
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ hn
  have heq : K^5=G*Q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n (K^5))).symm
  have he : n=G*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n (K^5))).symm
  have hQ : 0<Q := Nat.pos_of_mul_pos_left (heq ▸ Nat.pow_pos hK : 0<G*Q)
  have hm : 0<m := Nat.pos_of_mul_pos_left (he ▸ hn : 0<G*m)
  have hmQ : m*Q≤n := (Nat.mul_le_mul_left m (ratio_size hn hK hd)).trans
    ((Nat.mul_comm m G).trans he.symm).le
  let T := budget (m*Q)
  have hT : 0<T := by unfold T budget height; positivity
  have ht0 : T^(24*(4*q)) ≤ n := small_cost (Nat.mul_pos hm hQ) hmQ ht
  have ht1 : T^(4*(16*q)) ≤ n := (Nat.pow_le_pow_right hT (by omega : 4*(16*q)≤24*(4*q))).trans ht0
  let L := T^4*w
  have hL : L^(8*q) ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul,show 8*q*2=16*q by omega, pow_two n]
    unfold L
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul ht1 hw0
  apply split_window hq hn ht hK hd (show 0<L by unfold L; positivity) _ _ hu
  · intro b hb hb' h9
    have hb0 : b≤n := hb'.trans ((Nat.le_self_pow (by omega : 24*(4*q)≠0) _).trans
      (small_cost hm ((Nat.le_mul_of_pos_right m hQ).trans hmQ) ht))
    have sol := hc b Q hb hb0 h9 hQ ((Nat.le_mul_of_pos_left Q hm).trans hmQ)
    intro u hu0
    obtain ⟨a,ha,hal,he1,hac,hv⟩ := sol u hu0
    exact ⟨a,ha,hal.trans (Nat.mul_le_mul_right w (absorb hm hQ hb')),he1,hac,hv⟩
  · exact (Nat.mul_le_mul_left _ hL).trans (by rw [← _root_.pow_succ]; exact hl)

#print axioms artin_window
end Erdos1107.Flex.Mixed
