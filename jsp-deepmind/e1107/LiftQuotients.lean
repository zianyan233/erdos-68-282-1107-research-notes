import CubeLift
/-! AF 全部商推到 m³ ≤ (3h)⁵；h 的除数稠密，例如所有质因数不超过 38。 -/
namespace Erdos1107.CubeLift
open Nat Window ThreeQuotients

theorem budget {u s h D r : ℕ} (hs : s≤4) (hm : (s*u)^3≤(3*h)^5)
    (hr : r^3≤27*u^2) (hu : u≤(2*D)^15) : s*r≤38*(h*D) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 15≠0)).mp
  calc
    (s*r)^15 = s^15*(r^3)^5 := by ring
    _ ≤ s^15*(27*u^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = 27^5*s^6*((s*u)^3)^3*u := by ring
    _ ≤ 27^5*4^6*((3*h)^5)^3*(2*D)^15 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
        (Nat.pow_le_pow_left hm _)) hu
    _ = (27^5*4^6*3^15*2^15)*(h*D)^15 := by ring
    _ ≤ 38^15*(h*D)^15 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (mul_pow _ _ _).symm

theorem odd_scale (h s t : ℕ) (hs : s∣4) :
    Full 3 ((3600*h)^5*(s*t^3)) := by
  have h0 : Smooth 3600 3600 := Smooth.of_dvd (by decide) dvd_rfl
  have hs0 := Smooth.of_dvd (S:=3600) (Nat.pos_of_dvd_of_pos hs (by decide))
      (dvd_trans hs (by decide))
  rw [show (3600*h)^5*(s*t^3)=3600^3*(3600^2*s)*(h^5*t^3) by ring]
  exact full_mul (((h0.pow 2).mul hs0).full 3)
    (full_mul (full_of_le_full 3 _ (show 3≤5 by decide) (full_pow h 5)) (full_pow t 3))

theorem odd_quotient {h : ℕ} (hh : 0<h) (hd : Dense h)
    (s u : ℕ) (hs : s∣4) (ho : u%2=1) (hm : (s*u)^3≤(3*h)^5) :
    SumOfRPowerful 3 ((3600*h)^5*(s*u)) := by
  obtain ⟨a,t,r,he,hr,hu⟩ := dyadic u ho
  have hb := budget (Nat.le_of_dvd (by decide) hs) hm hr hu.le
  have hx := odd_scale h s t hs
  rw [he,show (3600*h)^5*(s*(t^3+(2^a)^5*r))=
      (3600*(h*2^a))^5*(s*r)+(3600*h)^5*(s*t^3) by ring]
  by_cases e : 0<s*r
  · exact with_tail (Nat.mul_pos hh (Nat.pow_pos (by decide))) (dense_double hh hd a)
      _ e hb _ hx
  · rw [show s*r=0 by omega,mul_zero,zero_add]
    exact (four_iff _).mpr ⟨0,0,0,_,Full.zero_right _,Full.zero_right _,Full.zero_right _,
      hx,by simp⟩

theorem window {h : ℕ} (hh : 0<h) (hd : Dense h) (m : ℕ) (hm : m^3≤(3*h)^5) :
    SumOfRPowerful 3 ((3600*h)^5*m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m=0
    · exact ⟨[],by simp,by simp,by simp [hz]⟩
    by_cases he : 8∣m
    · obtain ⟨k,hk⟩ := he
      have hkm : k<m := by omega
      have hr := ih k hkm ((Nat.pow_le_pow_left hkm.le 3).trans hm)
      rw [hk,mul_left_comm]
      exact Quotients.scale (full_pow 2 3) hr
    have he' : ∃ s u : ℕ, s∣4 ∧ u%2=1 ∧ m=s*u := by
      by_cases h4 : 4∣m
      · exact ⟨4,m/4,by decide,by omega,by omega⟩
      by_cases h2 : 2∣m
      · exact ⟨2,m/2,by decide,by omega,by omega⟩
      exact ⟨1,m,by decide,by omega,by omega⟩
    obtain ⟨s,u,hs,ho,rfl⟩ := he'
    exact odd_quotient hh hd s u hs ho hm

theorem smooth_window (h : ℕ) (hh : 0<h) (hs : ∀ p : ℕ, p.Prime → p∣h → p≤38) :
    ∀ m : ℕ, m^3≤(3*h)^5 → SumOfRPowerful 3 ((3600*h)^5*m) :=
  window hh (small_primes h hh hs)

#print axioms budget
#print axioms odd_scale
#print axioms odd_quotient
#print axioms window
#print axioms smooth_window
end Erdos1107.CubeLift

