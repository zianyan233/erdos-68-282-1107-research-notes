import MixedFifth

/-! BE：将解析上自然的 K、gcd(n,K^5)、n 幂窗，连回原文的 eventually。 -/
namespace Erdos1107.Flex.Mixed
open Nat Finset Filter

lemma fee_bound {m Q : ℕ} (hm : 0<m) (hQ : 0<Q) :
    fee m Q ≤ budget (m*Q)^4 := by
  let Z := m*Q
  have hp : 0<Z := Nat.mul_pos hm hQ
  have c (x : ℕ) (h : x∣Z) : x.primeFactors.card≤Z.primeFactors.card := by
    apply card_le_card
    intro p hd
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hd
    exact mem_primeFactors.mpr ⟨pp,pd.trans h,hp.ne'⟩
  have h1 : budget m≤budget Z := Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 10 (Nat.succ_le_succ (Nat.mul_le_mul_left 8
       (Nat.pow_le_pow_right (by decide) (c m (dvd_mul_right m Q)))))) _
  have h2 : 6^Q.primeFactors.card≤budget Z := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 1≤6) (c Q (dvd_mul_left Q m)))
    apply le_trans _ (Nat.le_self_pow (by decide : 40≠0) (10*(8*6^Z.primeFactors.card+1)))
    omega
  have h3 : 6≤budget Z := by
    apply le_trans _ (Nat.le_self_pow (by decide : 40≠0) (10*(8*6^Z.primeFactors.card+1)))
    omega
  calc
    fee m Q ≤ budget Z * (budget Z)^2 * budget Z :=
      Nat.mul_le_mul (Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 _)) h2
    _ = _ := by unfold Z;ring

theorem full_gcd {n K : ℕ} (hd : K^3 ∣ n) : Full 3 (n.gcd (K^5)) := by
  have hc : K^3 ∣ n.gcd (K^5) := Nat.dvd_gcd hd (Nat.pow_dvd_pow K (by decide))
  intro p hp
  obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hp
  have hpK := pp.dvd_of_dvd_pow (pd.trans (Nat.gcd_dvd_right n (K^5)))
  exact (pow_dvd_pow_of_dvd hpK _).trans hc

lemma ratio_size {n K : ℕ} (hn : 0<n) (hK : 0<K) (hd : K^3∣n) :
    K^5/n.gcd (K^5) ≤ n.gcd (K^5) := by
  let G := n.gcd (K^5)
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ hn
  have hkg : K^3≤G := Nat.le_of_dvd hg (Nat.dvd_gcd hd (Nat.pow_dvd_pow K (by decide)))
  apply Nat.le_of_mul_le_mul_left _ hg
  change G*(K^5/G) ≤ G*G
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right n (K^5))]
  calc
    K^5 ≤ K^6 := Nat.pow_le_pow_right hK (by decide)
    _ = K^3*K^3 := by ring
    _ ≤ _ := Nat.mul_le_mul hkg hkg

theorem window_twists {n q K X : ℕ} (hq : 0<q) (hn : 0<n)
    (ht : threshold (4*q)≤n) (hK : 0<K) (hd : K^3∣n) (hx : 0<X)
    (hTw : ∀ b : ℕ, 0<b → b≤budget (n/n.gcd (K^5)) → 9∣b →
      twists b (K^5/n.gcd (K^5)) X)
    (hl : n^(3*q+1)*X^(2*q)≤(n.gcd (K^5))^(4*q))
    (hu : K^(6*q)*n≤n^q) : PositiveFour n := by
  let G := n.gcd (K^5)
  let m := n/G
  let Q := K^5/G
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ hn
  have heq : K^5=G*Q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n (K^5))).symm
  have he : n=G*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n (K^5))).symm
  have hc : m.Coprime Q := Nat.coprime_div_gcd_div_gcd hg
  have hQ : 0<Q := Nat.pos_of_mul_pos_left (heq ▸ Nat.pow_pos hK : 0<G*Q)
  have hm : 0<m := Nat.pos_of_mul_pos_left (he ▸ hn : 0<G*m)
  have hmQ : m*Q≤n := by
    calc
      m*Q ≤ m*G := Nat.mul_le_mul_left m (ratio_size hn hK hd)
      _ = n := (Nat.mul_comm _ _).trans he.symm
  let T := fee m Q
  have htT : T^(24*q)≤n := by
    calc
      _ ≤ (budget (m*Q)^4)^(24*q) := Nat.pow_le_pow_left (fee_bound hm hQ) _
      _ = budget (m*Q)^(24*(4*q)) := by rw [← pow_mul];congr 1;ring
      _ ≤ n := small_cost (Nat.mul_pos hm hQ) hmQ ht
  have ht' : T^q≤n := (Nat.pow_le_pow_right (by unfold T fee cost budget height;positivity)
    (by omega : q≤24*q)).trans htT
  have h1 : K*Q*T≤m := by
    apply Nat.le_of_mul_le_mul_left _ hg
    apply (Nat.pow_le_pow_iff_left hq.ne').mp
    calc
      _ = K^(6*q)*T^q := by
        rw [show G*(K*Q*T)=(G*Q)*K*T by ring,←heq,←_root_.pow_succ,mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ht' |>.trans (by rw [←he];exact hu)
  have h2 : T^24*X^2*m^3≤G := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=3) hg)
    apply (Nat.pow_le_pow_iff_left hq.ne').mp
    calc
      _ = n^(3*q)*T^(24*q)*X^(2*q) := by
        rw [show G^3*(T^24*X^2*m^3)=(G*m)^3*T^24*X^2 by ring,
          ←he,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
      _ ≤ n^(3*q)*n*X^(2*q) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htT)
      _ = n^(3*q+1)*X^(2*q) := by rw [_root_.pow_succ]
      _ ≤ G^(4*q) := hl
      _ = _ := by rw [← _root_.pow_succ, ← pow_mul]
  exact he.symm ▸ with_twists hK hg hQ hm (full_gcd hd) heq hc hx hTw h1 h2

theorem mixed_window_eventually (q : ℕ) (hq : 0<q) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, 0<K → K^3∣n → tame (K^5/n.gcd (K^5)) →
      n^(3*q+1)≤(n.gcd (K^5))^(4*q) → K^(6*q)*n≤n^q → SumOfRPowerful 3 n := by
  filter_upwards [eventually_ge_atTop (threshold (4*q)),eventually_ge_atTop 1] with n ht hn
  intro K hK hd hi hl hu
  apply positive_goal
  apply window_twists hq hn ht hK hd (by decide : 0<1) _ _ hu
  · exact fun _ _ _ h9 => tame_twists ((by decide : 3∣9).trans h9) hi
  · simpa using hl

#print axioms fee_bound
#print axioms full_gcd
#print axioms ratio_size
#print axioms window_twists
#print axioms mixed_window_eventually
end Erdos1107.Flex.Mixed
