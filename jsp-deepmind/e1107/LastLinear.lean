import FlatTail
/-! 最后一项 S⁵W；W 在 H 的长线性区间内，且 W≡FH mod G。 -/
namespace Erdos1107.Flex.Contact
open Nat

def Lift (H G W : ℕ) : Prop :=
  ∀ s : ℕ, (∀ p, p.Prime → p ∣ G → p ∣ H → p ∣ s) → Full 3 (s^5*W)

lemma lift_tail {H F G : ℕ} (hg : 0<G) (hf : Full 3 (Nat.gcd F G)) :
    ∃ A Q z : ℕ, 0<A ∧ A≤G ∧ 0<Q ∧ Q≤G ∧
       ∀ t : ℕ, t ≡ z [MOD G*Q] → A*t^3 ≡ F*H [MOD G] ∧ Lift H G (A*t^3) := by
  obtain ⟨A,ha,ha',he⟩ := small_rep hg (F*H)
  let Q := out A G
  obtain ⟨z,h1,h2⟩ := chineseRemainder (out_coprime A G).symm 1 0
  refine ⟨A,Q,z,ha,ha',out_pos ha _,(Nat.le_of_dvd ha (out_dvd _ _)).trans ha',?_⟩
  intro t ht
  have ht1 := (ht.of_dvd (dvd_mul_right _ _)).trans h1
  have ht2 : Q ∣ t := modEq_zero_iff_dvd.mp ((ht.of_dvd (dvd_mul_left _ _)).trans h2)
  refine ⟨ModEq.trans (by simpa using (ht1.pow 3).mul_left A) he,?_⟩
  intro s hs p hp
  obtain ⟨hp,hpd,_⟩ := mem_primeFactors.mp hp
  have liftS (h : p ∣ s) : p^3 ∣ s^5*(A*t^3) :=
    dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow_of_dvd h 3)
      (Nat.pow_dvd_pow s (by decide : 3≤5))) _
  have liftt (h : p ∣ t) : p^3 ∣ s^5*(A*t^3) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _) _
  rcases hp.dvd_mul.mp hpd with h|h
  · exact liftS (hp.dvd_of_dvd_pow h)
  rcases hp.dvd_mul.mp h with h|h
  · by_cases hd : p ∣ G
    · rcases hp.dvd_mul.mp ((he.dvd_iff hd).mp h) with hF|hH
      · have h3 : p^3 ∣ Nat.gcd F G :=
          hf p (mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd hF hd,(Nat.gcd_pos_of_pos_right F hg).ne'⟩)
        obtain ⟨hF3,hG3⟩ := Nat.dvd_gcd_iff.mp h3
        have hA3 := (he.dvd_iff hG3).mpr (dvd_mul_of_dvd_left hF3 _)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA3 _) _
      exact liftS (hs p hp hd hH)
    exact liftt (dvd_trans (in_out hp ha h hd) ht2)
  exact liftt (hp.dvd_of_dvd_pow h)

def cutoff (J G : ℕ) := 27*G^7*(J+1)^2

theorem pick {H F G : ℕ} (J : ℕ) (hg : 0<G) (hf : Full 3 (Nat.gcd F G))
    (hH : cutoff J G ≤ H) :
    ∃ W : ℕ, 0<W ∧ J*H ≤ W ∧ W ≤ (J+1)*H ∧ W ≡ F*H [MOD G] ∧ Lift H G W := by
  obtain ⟨A,Q,z,ha,ha',hq,hq',hz⟩ := lift_tail (H:=H) hg hf
  have hc : A*(G*Q)^3 ≤ G^7 := calc
    _ ≤ G*(G*G)^3 := Nat.mul_le_mul ha'
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left G hq') _)
    _ = _ := by ring
  have h7 : G^7≤cutoff J G := (Nat.le_mul_of_pos_left _ (by decide : 0<27)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos J)))
  let U := (J+1)*H
  have h1 := (hc.trans (h7.trans hH)).trans (Nat.le_mul_of_pos_left H (Nat.succ_pos J))
  obtain ⟨t,ht,htz,hlo,hhi⟩ := last_root ha (Nat.mul_pos hg hq) h1 z
  obtain ⟨he,hs⟩ := hz t htz
  refine ⟨A*t^3,by positivity,?_,hlo,he,hs⟩
  have el : U=A*t^3+(U-A*t^3) := (Nat.add_sub_of_le (show A*t^3≤U from hlo)).symm
  have h2 : U-A*t^3 ≤ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    calc
      _ ≤ 27*A*(G*Q)^3*U^2 := cubic_gap el hhi
      _ = 27*(A*(G*Q)^3)*U^2 := by ring
      _ ≤ 27*G^7*U^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 hc)
      _ = cutoff J G*H^2 := by unfold U cutoff;ring
      _ ≤ H*H^2 := Nat.mul_le_mul_right _ hH
      _ = H^3 := by ring
  unfold U at h2
  rw [add_mul,one_mul] at h2
  omega

#print axioms lift_tail
#print axioms pick
end Erdos1107.Flex.Contact
