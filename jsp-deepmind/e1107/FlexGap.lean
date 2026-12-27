import FlexLift
namespace Erdos1107.Flex
open Nat

lemma cubic_gap {A t E U R : ℕ} (he : U=A*t^3+R) (hu : U<A*(t+E)^3) :
    R^3 ≤ 27*A*E^3*U^2 := by
  have h : R ≤ A*E*(3*t^2+3*t*E+E^2) := by nlinarith
  have h1 : R ≤ 3*A*E*(t+E)^2 := by nlinarith [Nat.zero_le (A*t*E^2),Nat.zero_le (A*E^3)]
  have h2 : R*(t+E) ≤ 3*E*U := by
    by_cases ht : t≤2*E
    · nlinarith [Nat.mul_le_mul_left R ht, Nat.zero_le (E*A*t^3)]
    · have hx := Nat.mul_le_mul_left (t-2*E) h
      rw [Nat.sub_mul,Nat.sub_mul] at hx
      have e1 := Nat.sub_add_cancel (Nat.mul_le_mul_right R (show 2*E≤t by omega))
      have e2 := Nat.sub_add_cancel (Nat.mul_le_mul_right (A*E*(3*t^2+3*t*E+E^2))
        (show 2*E≤t by omega))
      nlinarith [Nat.zero_le (A*t^2*E^2), Nat.zero_le (A*t*E^3), Nat.zero_le (A*E^4)]
  calc
    _ = R^2*R := by ring
    _ ≤ R^2*(3*A*E*(t+E)^2) := Nat.mul_le_mul_left _ h1
    _ = 3*A*E*(R*(t+E))^2 := by ring
    _ ≤ 3*A*E*(3*E*U)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = _ := by ring

lemma last_root {A E U : ℕ} (ha : 0<A) (he : 0<E) (hu : A*E^3≤U) (z : ℕ) :
    ∃ t : ℕ, 0<t ∧ t ≡ z [MOD E] ∧ A*t^3≤U ∧ U<A*(t+E)^3 := by
  let P (t : ℕ) := A*t^3 ≤ U ∧ t ≡ z [MOD E]
  let _ : DecidablePred P := fun t => by dsimp [P]; infer_instance
  let t := Nat.findGreatest P U
  have bd {v : ℕ} (h : P v) : v ≤ U :=
    (Nat.le_self_pow (by decide : 3≠0) v).trans
      ((Nat.le_mul_of_pos_left _ ha).trans h.1)
  obtain ⟨w,hw,hw',hwz⟩ := small_rep he z
  have hw0 : P w :=
    ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw' _)).trans hu,hwz⟩
  have ht : P t := Nat.findGreatest_spec (P:=P) (bd hw0) hw0
  refine ⟨t,hw.trans_le (Nat.le_findGreatest (P:=P) (bd hw0) hw0),ht.2,ht.1,?_⟩
  by_contra! h
  have h' : P (t+E) := by
    refine ⟨h,?_⟩
    simpa only [add_zero] using ht.2.add (modEq_zero_iff_dvd.mpr (dvd_refl E))
  have hl : t+E ≤ t := Nat.le_findGreatest (P:=P) (bd h') h'
  omega

theorem hit_window {A M Q U k z H : ℕ} (ha : 0<A) (hM : 0<M) (hQ : 0<Q)
    (hu : A*(M*Q)^3 ≤ U) (hk : 40^3*27*A*Q^3*U^2 ≤ k^3)
    (hz : ∀ t, t ≡ z [MOD M*Q] → A*t^3 ≡ U [MOD M] ∧ Full 3 (H^5*A*t^3)) :
    ∃ t r : ℕ, 0<t ∧ Full 3 (H^5*A*t^3) ∧ U=A*t^3+M*r ∧ 40*r≤k := by
  obtain ⟨t,ht,htz,htl,htu⟩ := last_root ha (Nat.mul_pos hM hQ) hu z
  obtain ⟨hte,hf⟩ := hz t htz
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' htl).mp hte
  have he : U=A*t^3+M*r := by omega
  refine ⟨t,r,ht,hf,he,?_⟩
  have hc := cubic_gap he htu
  have bound : M^3*(40*r)^3 ≤ M^3*k^3 := by
    calc
    _ = 40^3*(M*r)^3 := by ring
    _ ≤ 40^3*(27*A*(M*Q)^3*U^2) := Nat.mul_le_mul_left _ hc
    _ = M^3*(40^3*27*A*Q^3*U^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hk
  exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    (Nat.le_of_mul_le_mul_left bound (Nat.pow_pos hM))

#print axioms cubic_gap
#print axioms last_root
#print axioms hit_window
end Erdos1107.Flex
