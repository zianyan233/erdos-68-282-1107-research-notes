import FlexGap
import Mathlib.Data.Nat.Log
namespace Erdos1107.Flex
open Nat

lemma choose_scale {p H m T : ℕ} (hp : 1<p) (hp' : p≤T) (hH : 0<H) (h : H*T≤m) :
    ∃ a : ℕ, H*T*(p^a)^6≤m ∧ m < H*T^7*(p^a)^6 := by
  let a := Nat.log (p^6) (m/(H*T))
  have ht : 0<T := by omega
  have h0 := Nat.mul_pos hH ht
  have hh : 1 ≤ m/(H*T) := (Nat.le_div_iff_mul_le h0).mpr (by simpa)
  have hl := Nat.pow_log_le_self (p^6) (show m/(H*T) ≠ 0 by omega)
  have ho : 1<p^6 := Nat.one_lt_pow (by decide) hp
  have hu := Nat.lt_pow_succ_log_self ho (m/(H*T))
  change (p^6)^a≤_ at hl
  change _ < (p^6)^(a+1) at hu
  refine ⟨a,?_,?_⟩
  · rw [Nat.mul_comm,← Nat.le_div_iff_mul_le h0,← pow_mul,mul_comm a, pow_mul]
    exact hl
  · apply ((Nat.div_lt_iff_lt_mul h0).mp hu).trans_le
    rw [_root_.pow_succ]
    calc
      _ ≤ (p^6)^a*T^6*(H*T) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp' _))
      _ = H*T^7*(p^a)^6 := by rw [← pow_mul,mul_comm 6 a,pow_mul];ring

lemma scale_facts {H m T D : ℕ} (hT : 100≤T) (hm : 0<m)
    (hu : T^24*m^3≤H^5) (h1 : H*T*D^6≤m) (h2 : m < H*T^7*D^6) :
    T^14*D^15≤m ∧ T^8*m^2≤(H*D)^3 := by
  have ht : 0<T := by omega
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) hm)
    calc
      _ ≤ ((T^14*D^15)^2*m^3)*T := Nat.le_mul_of_pos_right _ ht
      _ = T^24*m^3*(T^5*D^30) := by ring
      _ ≤ H^5*(T^5*D^30) := Nat.mul_le_mul_right _ hu
      _ = (H*T*D^6)^5 := by ring
      _ ≤ m^5 := Nat.pow_le_pow_left h1 _
      _ = m^2*m^3 := by ring
  · apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=7) ht)
    calc
      _ ≤ ((T^8*m^2)^2*T^7)*T := Nat.le_mul_of_pos_right _ ht
      _ = T^24*m^3*m := by ring
      _ ≤ H^5*(H*T^7*D^6) := Nat.mul_le_mul hu h2.le
      _ = ((H*D)^3)^2*T^7 := by ring

lemma seed_size {A B Q T D m U : ℕ} (ht : 100≤T)
    (ha : A≤B) (hb : B≤T) (hq : Q≤A)
    (hs : T^14*D^15≤m) (hu : m≤2*U) :
    A*(B*D^5*Q)^3≤U := by
  have h1 : 2≤T^7 := by
    have := Nat.le_self_pow (by decide : 7≠0) T
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  calc
    _ ≤ T^7*(T*(T*D^5*T)^3) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul (ha.trans hb) (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) (hq.trans (ha.trans hb))) _))
    _ = T^14*D^15 := by ring
    _ ≤ _ := hs.trans hu

lemma window_size {A Q T k m U : ℕ} (ht : 100≤T) (ha : A≤T) (hq : Q≤A)
    (hs : T^8*m^2≤k^3) (hu : U≤m) :
    40^3*27*A*Q^3*U^2≤k^3 := by
  have h1 : 40^3*27≤T^4 :=
    le_trans (by decide : (40:ℕ)^3*27≤100^4) (Nat.pow_le_pow_left ht _)
  calc
    _ ≤ T^4*T*T^3*m^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 ha)
        (Nat.pow_le_pow_left (hq.trans ha) _)) (Nat.pow_le_pow_left hu _)
    _ = T^8*m^2 := by ring
    _ ≤ _ := hs

#print axioms choose_scale
#print axioms scale_facts
#print axioms seed_size
#print axioms window_size
end Erdos1107.Flex
