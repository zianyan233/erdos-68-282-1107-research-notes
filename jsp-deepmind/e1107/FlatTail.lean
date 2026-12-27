import FlatBase
namespace Erdos1107.Flex.Flat
open Nat

def Clear (H m B M : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ M → m ≡ B [MOD p] →
    p ∣ H ∨ (p^3 ∣ M ∧ m ≡ B [MOD p^3])

lemma prepare {H m B M : ℕ} (hM : 0<M) (hs : Clear H m B M) :
    ∃ A Q z : ℕ, 0<A ∧ A≤M ∧ 0<Q ∧ Q≤M ∧
      ∀ t : ℕ, t ≡ z [MOD M*Q] →
         B+A*t^3 ≡ m [MOD M] ∧ Full 3 (H^5*(A*t^3)) := by
  obtain ⟨U,hU⟩ := mod_compl hM B m
  obtain ⟨A,hA,hA',he⟩ := small_rep hM U
  have he' := (he.add_left B).trans hU
  let Q := out A M
  obtain ⟨z,h1,h2⟩ := chineseRemainder (out_coprime A M).symm 1 0
  refine ⟨A,Q,z,hA,hA',out_pos hA _,(Nat.le_of_dvd hA (out_dvd _ _)).trans hA',?_⟩
  intro t ht
  have ht1 := (ht.of_dvd (dvd_mul_right _ _)).trans h1
  have ht2 : Q ∣ t := modEq_zero_iff_dvd.mp ((ht.of_dvd (dvd_mul_left _ _)).trans h2)
  refine ⟨?_,?_⟩
  · apply ModEq.trans _ he'
    exact ModEq.add_left _ (by simpa using (ht1.pow 3).mul_left A)
  intro p hp
  obtain ⟨hp,hpd,_⟩ := mem_primeFactors.mp hp
  have liftH (h : p ∣ H) : p^3 ∣ H^5*(A*t^3) :=
    dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow_of_dvd h 3)
      (Nat.pow_dvd_pow H (by decide : 3≤5))) _
  have liftt (h : p ∣ t) : p^3 ∣ H^5*(A*t^3) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _) _
  rcases hp.dvd_mul.mp hpd with h|h
  · exact liftH (hp.dvd_of_dvd_pow h)
  rcases hp.dvd_mul.mp h with h|h
  · by_cases hd : p ∣ M
    · have hm : m ≡ B [MOD p] := by
        apply ModEq.trans (he'.symm.of_dvd hd)
        simpa using (modEq_zero_iff_dvd.mpr h).add_left B
      rcases hs p hp hd hm with hh|⟨hd3,hm3⟩
      · exact liftH hh
      have hA3 : p^3 ∣ A := by
        apply modEq_zero_iff_dvd.mp
        apply ModEq.add_left_cancel' B
        rw [add_zero]
        exact (he'.of_dvd hd3).trans hm3
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA3 _) _
    exact liftt (dvd_trans (in_out hp hA h hd) ht2)
  exact liftt (hp.dvd_of_dvd_pow h)

lemma fill {W H m L F S M : ℕ} (hH : 0<H) (hw : 0<W) (hf : Full 3 W)
    (ht : Strip L F S) (hM : 0<M) (hd : W*S ∣ M)
    (hs : Clear H m (W*(F*H)) M)
    (hl : W*(L*H)+M^7 ≤ m) (hu : 27*M^7*m^2 ≤ (W*H)^3) :
    PositiveFour (H^5*m) := by
  obtain ⟨A,Q,z,hA,hA',hQ,hQ',hz⟩ := prepare hM hs
  have hc : A*(M*Q)^3 ≤ M^7 := calc
    _ ≤ M*(M*M)^3 := Nat.mul_le_mul hA'
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left M hQ') _)
    _ = _ := by ring
  let U := m-W*(L*H)
  have hU : M^7 ≤ U := by unfold U;omega
  obtain ⟨t,ht',htz,hlo,hhi⟩ := last_root hA (Nat.mul_pos hM hQ) (hc.trans hU) z
  obtain ⟨he,hfull⟩ := hz t htz
  have he' : A*t^3 ≤ m := hlo.trans (Nat.sub_le _ _)
  have hR : m=A*t^3+(m-A*t^3) := by omega
  have em : m-A*t^3 ≡ W*(F*H) [MOD W*S] := by
    apply ModEq.add_left_cancel' (A*t^3)
    rw [add_comm (A*t^3) (W*(F*H)),←hR]
    exact he.symm.of_dvd hd
  obtain ⟨T,hT⟩ := (em.dvd_iff (dvd_mul_right W S)).mpr (dvd_mul_right W _)
  have eT : T ≡ F*H [MOD S] := ModEq.mul_left_cancel' hw.ne' (hT ▸ em)
  have el : L*H ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hw
    unfold U at hlo
    omega
  have eU : U=A*t^3+(U-A*t^3) := by omega
  have bound : U-A*t^3 ≤ W*H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    apply (cubic_gap eU hhi).trans
    rw [mul_assoc 27 A]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 27 hc)
      (Nat.pow_le_pow_left (show U≤m from Nat.sub_le _ _) _)) hu
  have er : T ≤ (L+1)*H := by
    apply Nat.le_of_mul_le_mul_left _ hw
    rw [add_mul,one_mul,mul_add]
    unfold U at bound
    omega
  exact tailFour (ht H T hH el er eT) hH hw hf (by positivity) hfull (by omega)

#print axioms prepare
#print axioms fill
end Erdos1107.Flex.Flat
