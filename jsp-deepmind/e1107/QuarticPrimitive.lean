import QuarticRaw
namespace Erdos1107.Twist
open Nat

lemma cancel {m h q x y z : ℕ} (hr : Raw m h q x y z) :
    ∃ X Y Z, Raw m h q X Y Z ∧ X.Coprime Y := by
  obtain ⟨hm,hh,ho,hq,he,⟨hx,hy,hz⟩,h1,h2⟩ := hr
  let g := Nat.gcd x y
  have hg : 0<g := Nat.gcd_pos_of_pos_left y (by omega)
  have gx : g ∣ x := Nat.gcd_dvd_left _ _
  have gy : g ∣ y := Nat.gcd_dvd_right _ _
  have hc : g.Coprime m := Nat.coprime_of_dvd (fun p hp hd hm' =>
    (h2 p hp hm').1 (dvd_trans hd gx))
  have gz : g^2 ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [←pow_mul,show 2*2=4 by decide]
    apply (hc.pow_left 4).dvd_of_dvd_mul_left
    rw [←he]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd gx _) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd gy _) _)
  let X := x/g
  let Y := y/g
  let Z := z/g^2
  have ex : x=g*X := (Nat.mul_div_cancel' gx).symm
  have ey : y=g*Y := (Nat.mul_div_cancel' gy).symm
  have ez : z=g^2*Z := (Nat.mul_div_cancel' gz).symm
  have dx : X ∣ x := ⟨g,ex.trans (Nat.mul_comm _ _)⟩
  have dy : Y ∣ y := ⟨g,ey.trans (Nat.mul_comm _ _)⟩
  have dz : Z ∣ z := ⟨g^2,ez.trans (Nat.mul_comm _ _)⟩
  refine ⟨X,Y,Z,⟨hm,hh,ho,hq,?_,⟨fun h => hx (h.trans dx),fun h => hy (h.trans dy),
    fun h => hz (h.trans dz)⟩,?_,?_⟩,Nat.coprime_div_gcd_div_gcd hg⟩
  · rw [ex,ey,ez] at he
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=4) hg)
    calc
      _ = h*(g*X)^4+q*(g*Y)^4 := by ring
      _ = m*(g^2*Z)^2 := he
      _ = _ := by ring
  · intro p hp hd
    obtain ⟨hp1,hp2,hp3⟩ := h1 p hp hd
    rw [ex] at hp1
    exact ⟨(hp.dvd_mul.mp hp1).resolve_left (fun h => hp2 (h.trans gy)),
      fun h => hp2 (h.trans dy),fun h => hp3 (h.trans dz)⟩
  · intro p hp hd
    obtain ⟨hp1,hp2,hp3⟩ := h2 p hp hd
    exact ⟨fun h => hp1 (h.trans dx),fun h => hp2 (h.trans dy),fun h => hp3 (h.trans dz)⟩

def Pair (m r s D : ℕ) : Prop :=
  0<r ∧ 0<s ∧ 0<D ∧ Full 3 r ∧ Full 3 s ∧ r≠s ∧ r+s=m*D^2 ∧ D.Coprime (2*m*r*s)

lemma to_pair {m h q x y z : ℕ} (hm : 9≤m) (hr : Raw m h q x y z)
    (hc : x.Coprime y) : Pair m (h*x^4) (q*y^4) z := by
  obtain ⟨h0,hh,ho,hq,he,⟨hx,hy,hz⟩,h1,h2⟩ := hr
  have hq' : 0<q := by omega
  have xp : 0<x := by omega
  have yp : 0<y := by omega
  have hqp {p : ℕ} (hp : p.Prime) (hd : p ∣ q) : p=2 := by
    rcases hq with rfl|rfl
    · exact False.elim (hp.not_dvd_one hd)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd))
  refine ⟨by positivity,by positivity,by omega,?_,?_,?_,he,?_⟩
  · intro p hp
    obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp hp
    have hd' : p ∣ x := (hp.dvd_mul.mp hd).elim (fun h => (h1 p hp h).1) hp.dvd_of_dvd_pow
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hd' _).trans
      (Nat.pow_dvd_pow x (by decide : 3≤4))) _
  · have hqf : Full 3 q := by rcases hq with rfl|rfl;exact full_pow 1 3;exact full_pow 2 3
    exact full_mul hqf (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _))
  · intro eq
    rcases hq with rfl|rfl
    · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show h≠1 by omega)
      rw [one_mul] at eq
      exact (h1 p hp hd).2.1 (hp.dvd_of_dvd_pow
        (show p ∣ y^4 from eq ▸ dvd_mul_of_dvd_left hd (x^4)))
    have dh : 2 ∣ h*x^4 := eq.symm ▸ dvd_mul_of_dvd_left (by decide : 2∣8) (y^4)
    exact hx (prime_two.dvd_of_dvd_pow ((prime_two.dvd_mul.mp dh).resolve_left ho))
  · apply Nat.coprime_of_dvd
    intro p hp hd
    have hp2 : p≠2 := fun h => hz (h ▸ hd)
    have hpm : ¬p ∣ m := fun h => (h2 p hp h).2.2 hd
    have hph : ¬p ∣ h := fun h => (h1 p hp h).2.2 hd
    have hpq : ¬p ∣ q := fun h => hp2 (hqp hp h)
    have hs : p ∣ h*x^4+q*y^4 := he.symm ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2≠0)) _
    have left (e : p ∣ h*x^4) : False := by
      have e' := (Nat.dvd_add_right e).mp hs
      have ex := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp e).resolve_left hph)
      have ey := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp e').resolve_left hpq)
      exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left ex)) ey
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((hp.dvd_mul.mp h).resolve_right hpm))
      exact left h
    exact left ((Nat.dvd_add_left h).mp hs)

theorem pair_exists {m : ℕ} (hm : 9≤m) : ∃ r s D, Pair m r s D := by
  obtain ⟨_,_,_,_,_,h⟩ := raw hm
  obtain ⟨_,_,_,he,hc⟩ := cancel h
  exact ⟨_,_,_,to_pair hm he hc⟩

#print axioms cancel
#print axioms to_pair
#print axioms pair_exists
end Erdos1107.Twist
