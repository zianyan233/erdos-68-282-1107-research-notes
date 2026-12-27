import QuadResidue
import FlexWeight

/-! 拆开相同的首根。两头权只需对指定的有限模数合格。 -/
namespace Erdos1107.Shared
open Nat Flex

def cap (r S : ℕ) := 1+S^r*S^r

lemma denominator {r S m : ℕ} (hr : 0<r) (hS : 0<S) (hm : 0<m) :
    ∃ L, 0<L ∧ L≤cap r S ∧ S^r<m*L ∧ (S*m).Coprime L := by
  by_cases h : S^r<m
  · exact ⟨1,by decide,by unfold cap;omega,by simpa,by simp⟩
  refine ⟨1+S^r*m,by positivity,Nat.add_le_add_left (Nat.mul_le_mul_left _
    (le_of_not_gt h)) _,?_,?_⟩
  · exact lt_of_lt_of_le ((Nat.le_mul_of_pos_right (S^r) hm).trans_lt
      (by omega : S^r*m<1+S^r*m)) (Nat.le_mul_of_pos_left _ hm)
  rw [Nat.coprime_add_iff_left (Nat.mul_dvd_mul (dvd_pow_self S hr.ne') (dvd_refl m))]
  simp

lemma split {r S m : ℕ} (hr : 0<r) (hS : 0<S) (hm : 0<m) :
    ∃ a b L : ℕ, 0<a ∧ 0<b ∧ 0<L ∧ Full r a ∧ a+b=m*L ∧
      (S*m).Coprime (L*b) ∧ L*b ≤ cap r S^2*m := by
  obtain ⟨L,hl,hu,hs,hc⟩ := denominator hr hS hm
  let a := (out S m)^r
  have ha : 0<a := Nat.pow_pos (out_pos hS m)
  have ha' : a < m*L := lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.le_of_dvd hS (out_dvd S m)) _) hs
  let b := m*L-a
  have he : a+b=m*L := Nat.add_sub_of_le ha'.le
  refine ⟨a,b,L,ha,by unfold b;omega,hl,full_pow _ _,he,hc.mul_right ?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hd hb
    by_cases hp' : p ∣ m
    · have h' := (Nat.dvd_add_left hb).mp
        (show p ∣ a+b from he.symm ▸ dvd_mul_of_dvd_left hp' L)
      exact (hp.coprime_iff_not_dvd.mp ((out_coprime S m).symm.of_dvd_left hp'))
        (hp.dvd_of_dvd_pow h')
    have hpS := (hp.dvd_mul.mp hd).resolve_right hp'
    have hd' : p ∣ a := dvd_pow (in_out hp hS hpS hp') hr.ne'
    have hpl := (hp.dvd_mul.mp (show p ∣ m*L from he ▸ dvd_add hd' hb)).resolve_left hp'
    exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)) hpl
  calc
    _ ≤ cap r S*(m*cap r S) := Nat.mul_le_mul hu
      ((show b≤m*L by omega).trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

lemma heads {r a b L m u : ℕ} (ha : 0<a) (hb : 0<b) (hl : 0<L) (hu : 0<u)
    (hf : Full r a) (he : a+b=m*L) :
    ∃ x y, 0<x ∧ 0<y ∧ Full r x ∧ Full r y ∧ x+y=m*((L*b)*u)^(r+1) := by
  let z := L^r*b^(r+1)*u^(r+1)
  have hz : 0<z := by unfold z;positivity
  have h : Full r z := full_mul (full_mul (full_pow _ _)
    (full_of_le_full _ _ (Nat.le_succ r) (full_pow _ _)))
    (full_of_le_full _ _ (Nat.le_succ r) (full_pow _ _))
  refine ⟨a*z,b*z,by positivity,by positivity,full_mul hf h,?_,?_⟩
  · rw [show b*z=L^r*b^(r+2)*u^(r+1) by unfold z;rw [_root_.pow_succ b (r+1)];ring]
    exact full_mul (full_mul (full_pow _ _)
      (full_of_le_full _ _ (by omega : r≤r+2) (full_pow _ _)))
      (full_of_le_full _ _ (Nat.le_succ r) (full_pow _ _))
  rw [←add_mul,he,mul_pow,mul_pow,_root_.pow_succ L]
  unfold z;ring

#print axioms denominator
#print axioms split
#print axioms heads
end Erdos1107.Shared
