import ContactRealize
import QuarticPrimitive
import Mathlib.Tactic.IntervalCases

namespace Erdos1107.Twist
open Nat Contact

lemma low_pair {m : ℕ} (hm : 0<m) (hb : m≤8) : ∃ r s D, Pair m r s D := by
  have fac (x y z : ℕ) : Full 3 (x^3*y^4*z^5) :=
    full_mul (full_mul (full_pow _ _) (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _)))
      (full_of_le_full _ _ (by decide : 3≤5) (full_pow _ _))
  interval_cases m
  · exact ⟨1,8,3,by decide,by decide,by decide,fac 1 1 1,fac 2 1 1,by decide,by decide,by decide⟩
  · exact ⟨707281,7189057,1987,by decide,by decide,by decide,fac 1 29 1,fac 193 1 1,
      by decide,by decide,by decide⟩
  · exact ⟨256,1331,23,by decide,by decide,by decide,fac 2 1 2,fac 11 1 1,
      by decide,by decide,by decide⟩
  · exact ⟨243,14641,61,by decide,by decide,by decide,fac 1 1 3,fac 1 11 1,
      by decide,by decide,by decide⟩
  · exact ⟨8,2197,21,by decide,by decide,by decide,fac 2 1 1,fac 13 1 1,
      by decide,by decide,by decide⟩
  · exact ⟨24389,390625,263,by decide,by decide,by decide,fac 29 1 1,fac 5 1 5,
      by decide,by decide,by decide⟩
  · exact ⟨97336,2924207,657,by decide,by decide,by decide,fac 46 1 1,fac 143 1 1,
      by decide,by decide,by decide⟩
  · exact ⟨8,64,3,by decide,by decide,by decide,fac 2 1 1,fac 4 1 1,
      by decide,by decide,by decide⟩

theorem ordered_pair {m : ℕ} (hm : 0<m) : ∃ r s D, Pair m r s D ∧ r<s := by
  obtain ⟨r,s,D,h⟩ := (show ∃ r s D, Pair m r s D from by
    by_cases h : 9≤m
    · exact pair_exists h
    exact low_pair hm (by omega))
  rcases lt_or_gt_of_ne h.2.2.2.2.2.1 with hr|hs
  · exact ⟨_,_,_,h,hr⟩
  obtain ⟨h1,h2,h3,fr,fs,he,hd,hc⟩ := h
  exact ⟨s,r,D,⟨h2,h1,h3,fs,fr,he.symm,(Nat.add_comm _ _).trans hd,
    by rw [show 2*m*s*r=2*m*r*s by ring];exact hc⟩,hs⟩

theorem ratio {m r s D : ℕ} (h : Pair m r s D) (hr : r<s) :
    Coprime 2 (D^2) ∧ m.Coprime (D^2) ∧
    ∃ k : ℚ, -1<k ∧ k<0 ∧ Red (D^2) k 1 ∧
      (m:ℚ)*k/(k-1)*(D:ℚ)^2=r ∧ -(m:ℚ)/(k-1)*(D:ℚ)^2=s := by
  obtain ⟨h1,h2,h3,fr,fs,he,hd,hc⟩ := h
  have c := hc.symm.pow_right 2
  simp only [Nat.coprime_mul_iff_left] at c
  obtain ⟨⟨⟨u2,um⟩,_⟩,us⟩ := c
  let k := -(r:ℚ)/s
  have hk : k<0 := div_neg_of_neg_of_pos (by simp [h1]) (by positivity)
  have ek : k*(s:ℚ)= -r := div_mul_cancel₀ _ (by positivity)
  have h0 : k-1≠0 := by linarith
  have et : (r:ℚ)+s=m*(D:ℚ)^2 := by exact_mod_cast hd
  refine ⟨u2,um,k,?_,hk,?_,?_,?_⟩
  · unfold k
    rw [lt_div_iff₀ (by positivity),neg_one_mul,neg_lt_neg_iff]
    exact_mod_cast hr
  · have eq : (r:ZMod (D^2))+s=0 := by
      rw [←Nat.cast_add,hd,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),mul_zero]
    refine ⟨-(r:ℤ),s,by omega,by simpa using (ZMod.isUnit_iff_coprime _ _).mpr us,
      by simpa using ek,?_⟩
    push_cast
    rw [one_mul]
    linear_combination -eq
  · rw [div_mul_eq_mul_div,div_eq_iff h0]
    linear_combination -k*et+ek
  · rw [div_mul_eq_mul_div,div_eq_iff h0]
    linear_combination et-ek

#print axioms low_pair
#print axioms ordered_pair
#print axioms ratio
end Erdos1107.Twist
