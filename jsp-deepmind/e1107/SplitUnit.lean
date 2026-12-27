import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! 分裂模上选择非平凡立方根，随后逆五次幂；只须一个三阶元。 -/
namespace Erdos1107.Split
open Nat

structure PrimeChoice (p : ℕ) : Prop where
  prime : p.Prime
  large : 5 < p
  three : 3 ∣ p-1
  five : (p-1).Coprime 5

lemma third {p n : ℕ} (hp : PrimeChoice p) (hn : 0<n) :
    ∃ w : ZMod (p^n), w ≠ 1 ∧ w^3=1 ∧ IsUnit (1-w) ∧ w^2+w+1=0 := by
  let : NeZero (p^n) := ⟨pow_ne_zero _ hp.prime.ne_zero⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod (p^n))ˣ := by
    rw [ZMod.card_units_eq_totient,totient_prime_pow hp.prime hn]
    exact dvd_mul_of_dvd_right hp.three _
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 3 hd
  let w : ZMod (p^n) := x
  have hw : w ≠ 1 := fun h => (by decide : (3:ℕ) ≠ 1)
    (hx.symm.trans (orderOf_eq_one_iff.mpr (Units.ext h)))
  have hc : w^3=1 := by
    have h := pow_orderOf_eq_one x
    rw [hx] at h
    exact congrArg Units.val h
  have hy : (1-w)*(w^2+w+1)=0 := calc
    _ = 1-w^3 := by ring
    _ = 0 := by rw [hc,sub_self]
  have hu : IsUnit (1-w) := by
    let t := (1-w).val
    have ht : (t : ZMod (p^n)) = 1-w := ZMod.natCast_zmod_val _
    rw [← ht,ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff hn]
    apply Coprime.symm
    apply hp.prime.coprime_iff_not_dvd.mpr
    intro hdv
    have hm : t+w.val ≡ 1 [MOD p^n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ht,ZMod.natCast_zmod_val]
      ring
    have he : w.val ≡ 1 [MOD p] := by
      have h := ((modEq_zero_iff_dvd.mpr hdv).add_right w.val).symm.trans
        (hm.of_dvd (dvd_pow_self _ hn.ne'))
      simpa only [zero_add] using h
    have h3 : w.val^2+w.val+1 ≡ 3 [MOD p] := ((he.pow 2).add he).add_right 1
    have hf : IsUnit (w^2+w+1) := by
      have h : IsUnit ((↑(w.val^2+w.val+1 : ℕ)) : ZMod (p^n)) := by
        rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff hn]
        apply Coprime.symm
        refine hp.prime.coprime_iff_not_dvd.mpr (fun h => ?_)
        have := Nat.le_of_dvd (by decide : 0<3) ((h3.dvd_iff (dvd_refl _)).mp h)
        have := hp.large
        omega
      push_cast at h
      rwa [ZMod.natCast_zmod_val] at h
    exact hw (sub_eq_zero.mp (hf.mul_right_cancel (hy.trans (zero_mul _).symm))).symm
  exact ⟨w,hw,hc,hu,hu.mul_left_cancel (hy.trans (mul_zero _).symm)⟩

theorem twist {p n u c : ℕ} (hp : PrimeChoice p) (hu : u.Coprime p)
    (hc : c.Coprime p) :
    ∃ y : ℕ, ∀ h t : ℕ, h ≡ y [MOD p^n] → u=t+c*h^5 →
      p^n ∣ u^2+u*t+t^2 := by
  by_cases hn : n=0
  · subst n; exact ⟨0,fun _ _ _ _ => by simp⟩
  let : NeZero (p^n) := ⟨pow_ne_zero _ hp.prime.ne_zero⟩
  have h5 : p.Coprime 5 := hp.prime.coprime_iff_not_dvd.mpr (fun h =>
    Nat.not_le_of_lt hp.large (Nat.le_of_dvd (by decide : 0 < 5) h))
  have hq : (Nat.card (ZMod (p^n))ˣ).Coprime 5 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
      totient_prime_pow hp.prime (Nat.pos_of_ne_zero hn)]
    exact (h5.pow_left _).mul_left hp.five
  obtain ⟨w,_,_,hw,hω⟩ := third hp (Nat.pos_of_ne_zero hn)
  let C := ZMod.unitOfCoprime c (hc.pow_right n)
  let U := ZMod.unitOfCoprime u (hu.pow_right n)
  obtain ⟨Y,hY⟩ := (powCoprime hq).surjective (C⁻¹*U*hw.unit)
  rw [powCoprime_apply] at hY
  have hYY : C * Y^5 = U * hw.unit := by rw [hY,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]
  have hz := congrArg Units.val hYY
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,C,U,ZMod.coe_unitOfCoprime,IsUnit.unit_spec] at hz
  refine ⟨(Y : ZMod (p^n)).val,?_⟩
  intro h t hh ht
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] at hh
  have h2 : (u : ZMod (p^n)) = t + c*(h:ZMod (p^n))^5 := by rw [ht]; push_cast; rfl
  rw [hh,hz] at h2
  have ht' : (t : ZMod (p^n)) = u*w := by linear_combination -h2
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ht']
  linear_combination (u:ZMod (p^n))^2*hω

#print axioms third
#print axioms twist
end Erdos1107.Split
