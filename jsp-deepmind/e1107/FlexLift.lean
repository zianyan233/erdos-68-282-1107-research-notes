import FlexSelect
namespace Erdos1107.Flex
open Nat Template

lemma tail_step {p M A t U : ℕ} (hp : p.Prime) (hm : 0<M) (hd : p ∣ M)
    (h3 : 3 ∣ p → False) (hu : ¬ p ∣ U) (h : A*t^3 ≡ U [MOD M]) :
    ∃ y, A*y^3 ≡ U [MOD M*p] := by
  have hin : ¬ p ∣ A*t^3 := fun ht => hu ((h.dvd_iff hd).mp ht)
  have hn : ¬p ∣ A := fun he => hin (dvd_mul_of_dvd_left he _)
  have ht : ¬p ∣ t := fun he => hin (dvd_mul_of_dvd_right (dvd_pow he (by decide : 3≠0)) _)
  have hc : (A*3*t^2).Coprime p := by
    have ha := (hp.coprime_iff_not_dvd.mpr hn).symm
    have hb := (hp.coprime_iff_not_dvd.mpr ht).symm
    have h3' := (show (Nat.Prime 3) by decide).coprime_iff_not_dvd.mpr h3
    exact (ha.mul_left h3').mul_left (hb.pow_left 2)
  obtain ⟨u,hu'⟩ := mod_compl (Nat.mul_pos hm hp.pos) (A*t^3) U
  have heu : M ∣ u := by
    apply modEq_zero_iff_dvd.mp
    apply ModEq.add_left_cancel' (A*t^3)
    rw [add_zero]
    exact (hu'.of_dvd (dvd_mul_right _ _)).trans h.symm
  obtain ⟨v,rfl⟩ := heu
  obtain ⟨z,hz⟩ := solve_linear hc v
  refine ⟨t+M*z,?_⟩
  have hdiv : M*p ∣ (M*z)^2 := by
    obtain ⟨q,hq⟩ := hd
    exact ⟨q*z^2,by rw [hq];ring⟩
  apply (((Template.taylor 3 t (M*z)).of_dvd hdiv).mul_left A).trans
  rw [show A*(t^3+3*t^(3-1)*(M*z)) = A*t^3+M*(A*3*t^2*z) by ring]
  exact ((hz.mul_left' M).add_left _).trans hu'

theorem tail_lift {p B A U : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hb : 0<B)
    (hd : p ∣ B) (hu : ¬p ∣ U) (ha : A ≡ U [MOD B]) (s : ℕ) :
    ∃ t, A*t^3 ≡ U [MOD B*p^s] := by
  have h3 : ¬3 ∣ p := fun h => (show 3≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)
  induction s with
  | zero => exact ⟨1, by simpa⟩
  | succ s ih =>
    obtain ⟨t,ht⟩ := ih
    rw [_root_.pow_succ,←mul_assoc]
    exact tail_step hp (Nat.mul_pos hb (Nat.pow_pos hp.pos)) (dvd_mul_of_dvd_left hd _)
      h3 hu ht

theorem tail_seed {H B U p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hb : 0<B)
    (hd : p ∣ B) (hu : ¬p ∣ U) (h8 : 8 ∣ B)
    (hs : ∀ l : ℕ, l.Prime → l ∣ B → l ∣ U → l ∣ H ∨ (l=2 ∧ l^3 ∣ U))
    (s : ℕ) :
    ∃ A Q z : ℕ, 0<A ∧ A≤B ∧ 0<Q ∧ Q≤A ∧
      (∀ t, t ≡ z [MOD B*p^s*Q] → A*t^3 ≡ U [MOD B*p^s] ∧ Full 3 (H^5*A*t^3)) := by
  obtain ⟨A,ha,ha',he⟩ := small_rep hb U
  obtain ⟨y,hy⟩ := tail_lift hp hp5 hb hd hu he s
  let Q := out A B
  have hq := out_coprime A B
  have hcp : Q.Coprime (B*p^s) := hq.mul_right ((hq.of_dvd_right hd).pow_right s)
  obtain ⟨z,hzy,hzq⟩ := chineseRemainder hcp.symm y 0
  refine ⟨A,Q,z,ha,ha',out_pos ha _,Nat.le_of_dvd ha (out_dvd A B),?_⟩
  intro t ht
  have hty := (ht.of_dvd (dvd_mul_right _ _)).trans hzy
  have hdt : Q ∣ t := modEq_zero_iff_dvd.mp ((ht.of_dvd (dvd_mul_left _ _)).trans hzq)
  refine ⟨((hty.pow 3).mul_left A).trans hy,?_⟩
  intro l hl
  obtain ⟨hl,hl',_⟩ := mem_primeFactors.mp hl
  have liftH (h : l ∣ H) : l^3 ∣ H^5*A*t^3 := by
    have h5 := dvd_trans (pow_dvd_pow_of_dvd h 3) (Nat.pow_dvd_pow H (by decide : 3≤5))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5 _) _
  have liftt (h : l ∣ t) : l^3 ∣ H^5*A*t^3 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
  rcases hl.dvd_mul.mp hl' with h|h
  · rcases hl.dvd_mul.mp h with h|h
    · exact liftH (hl.dvd_of_dvd_pow h)
    by_cases hdB : l ∣ B
    · rcases hs l hl hdB ((he.dvd_iff hdB).mp h) with hH|⟨rfl,hU⟩
      · exact liftH hH
      have hA3 : 2^3 ∣ A := (he.dvd_iff h8).mpr hU
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA3 _) _
    exact liftt (dvd_trans (in_out hl ha h hdB) hdt)
  exact liftt (hl.dvd_of_dvd_pow h)

#print axioms tail_step
#print axioms tail_lift
#print axioms tail_seed
end Erdos1107.Flex
