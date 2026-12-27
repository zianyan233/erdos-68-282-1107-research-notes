import QuarticChoice
import FlatBase
namespace Erdos1107.Twist
open Nat

def Raw (m h q x y z : ℕ) : Prop :=
  m=h+q ∧ 0<h ∧ ¬ 2 ∣ h ∧ (q=1 ∨ q=8) ∧
  h*x^4+q*y^4=m*z^2 ∧
  (¬2∣x ∧ ¬2∣y ∧ ¬2∣z) ∧
  (∀ p, p.Prime → p ∣ h → p ∣ x ∧ ¬p ∣ y ∧ ¬p ∣ z) ∧
  (∀ p, p.Prime → p ∣ m → ¬p ∣ x ∧ ¬p ∣ y ∧ ¬p ∣ z)

lemma translate {x : ℤ} {p : ℕ} : (x:ZMod p)=0 ↔ p ∣ x.natAbs :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans Int.natCast_dvd

lemma odd_units {p q : ℕ} {s : ℤ} (hp : p.Prime) (hn : p≠2)
    (hq : q=1 ∨ q=8) (hs : s=1 ∨ s=4 ∨ s=8) :
    (2:ZMod p)≠0 ∧ (q:ZMod p)≠0 ∧ (s:ZMod p)≠0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := by
    have hh : ¬p ∣ 2 := fun h => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hh
  have h4 : (4:ZMod p)≠0 := by
    rw [show (4:ZMod p)=2^2 by norm_num]
    exact pow_ne_zero _ h2
  have h8 : (8:ZMod p)≠0 := by
    rw [show (8:ZMod p)=2^3 by norm_num]
    exact pow_ne_zero _ h2
  refine ⟨h2,?_,?_⟩
  · rcases hq with rfl|rfl <;> simp [h8]
  · rcases hs with rfl|rfl|rfl <;> simp [h4,h8]

lemma curve_abs {h q m : ℕ} {P : Point} (hem : m=h+q)
    (he : Curve h q P) :
    h*P.X.natAbs^4+q*P.Y.natAbs^4=m*P.Z.natAbs^2 := by
  apply Int.ofNat_inj.mp
  have h4 (a : ℤ) : (a.natAbs:ℤ)^4=a^4 := by
    rw [show 4=2*2 by decide,_root_.pow_mul,_root_.pow_mul,Int.natAbs_pow_two]
  rw [hem]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  rw [h4,h4,Int.natAbs_pow_two]
  exact he

theorem raw {m : ℕ} (hm : 9≤m) : ∃ h q x y z, Raw m h q x y z := by
  obtain ⟨j,q,s,f,he,hq,hs,hv,hf⟩ := params hm
  let h := 2*j+1
  have hem : m=h+q := he
  have hn : ¬ 2 ∣ h := by unfold h;omega
  have hv' : Valid (h:ℤ) q s f := by unfold h;push_cast;exact hv
  let P := run f j
  have ht : ¬2∣P.X.natAbs ∧ ¬2∣P.Y.natAbs ∧ ¬2∣P.Z.natAbs := by
    obtain ⟨hx,hy,hz⟩ := track_two hf j
    simp only [←translate]
    exact ⟨hx ▸ one_ne_zero,hy ▸ one_ne_zero,hz ▸ one_ne_zero⟩
  refine ⟨h,q,P.X.natAbs,P.Y.natAbs,P.Z.natAbs,hem,by unfold h;omega,hn,hq,
    curve_abs hem (run_curve hv' j),ht,?_,?_⟩
  · intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨_,hu,hs'⟩ := odd_units hp (fun he => hn (he ▸ hd)) hq hs
    have hz : (h:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    obtain ⟨hy,hx,hz'⟩ := track_h (ZMod p) hv' hs' (by simpa using hz) (by simpa) j
    have he0 : 2*(j:ZMod p)+1=0 := by unfold h at hz;push_cast at hz;exact hz
    simp only [←translate]
    unfold P
    rw [hx,hz',he0,zero_mul]
    exact ⟨rfl,hy,pow_ne_zero _ hy⟩
  · intro p hp hd
    by_cases h2 : p=2
    · subst p;exact ht
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨htwo,hu,hs'⟩ := odd_units hp h2 hq hs
    have hz : (m:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hem,Nat.cast_add] at hz
    have eh : (h:ZMod p)= -(q:ZMod p) := eq_neg_of_add_eq_zero_left hz
    have hnz : 2*(j:ZMod p)+1≠0 := by
      have h1 := ne_of_eq_of_ne eh (neg_ne_zero.mpr hu)
      unfold h at h1
      push_cast at h1
      exact h1
    obtain ⟨hy,hx,hz'⟩ := track_m (ZMod p) hv' hs' (by simpa using eh)
      (by simpa) htwo j
    simp only [←translate]
    unfold P
    rw [hx,hz']
    have hneg : (-1:ZMod p)^j≠0 := pow_ne_zero _ (by simp)
    exact ⟨mul_ne_zero hneg hy,hy,mul_ne_zero (mul_ne_zero hneg hnz) (pow_ne_zero _ hy)⟩

#print axioms translate
#print axioms odd_units
#print axioms curve_abs
#print axioms raw
end Erdos1107.Twist
