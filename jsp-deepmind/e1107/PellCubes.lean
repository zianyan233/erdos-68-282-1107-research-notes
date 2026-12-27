import Pencils
/-! AC：连续商族。借 Pell 序列将间距降为所表示整数的平方根量级。 -/
namespace Erdos1107.PellCubes
open Nat

theorem pencil (k c j d : ℤ) (hd : c^2 = 240*k^2 + d) :
    81*(3*j^2+180*k^2+d)^3 +
     (3*(612*k^2+36*k*j+36*k*c-(3*j^2+d)))^3 +
     (3*(612*k^2+36*k*j-(3*j^2+d+36*k*c)))^3 +
     (3*(828*k^2-(3*j^2+72*k*j+d)))^3 =
      (216*k)^3*(5856*k^3+d*(j-3*k)) := by
  linear_combination 27*6*(36*k)^2*(612*k^2+36*k*j-(3*j^2+d))*hd

theorem step (k c : ℕ) (h : c^2=240*k^2+1) :
    (480*k+31*c)^2 = 240*(31*k+2*c)^2+1 := by
  nlinarith

theorem arbitrarily_large (L : ℕ) :
    ∃ k c : ℕ, L < k ∧ c^2=240*k^2+1 := by
  induction L with
  | zero => exact ⟨2,31,by decide,by decide⟩
  | succ L ih =>
    obtain ⟨k,c,hk,h⟩ := ih
    exact ⟨_,_,by show L+1 < 31*k+2*c; omega,step k c h⟩

def first (k : ℕ) := 5856*k^3-3*k

theorem consecutive (k c j : ℕ) (hk : 0 < k) (hc : c^2=240*k^2+1) (hj : j≤6*k) :
    SumOfRPowerful 3 ((216*k)^3*(first k+j)) := by
  have h1 : 1≤k^2 := Nat.one_le_pow 2 k hk
  have h2 : c≤16*k := by
    by_contra! hn
    nlinarith
  have h3 : k≤k^3 := by
    have h := Nat.mul_le_mul_left k h1
    nlinarith
  have h4 : 3*j^2 ≤ 36*k*j := by nlinarith
  have h5 : 36*k*c ≤ 576*k^2 := by nlinarith
  have h6 : 3*j^2+72*k*j+1 ≤ 828*k^2 := by nlinarith
  have h7 : 3*j^2+1+36*k*c ≤ 612*k^2+36*k*j := by omega
  have h8 : 3*j^2+1 ≤ 612*k^2+36*k*j+36*k*c := by omega
  have h9 : 3*k≤5856*k^3 := by omega
  let u := 3*j^2+180*k^2+1
  let v := 612*k^2+36*k*j+36*k*c-(3*j^2+1)
  let w := 612*k^2+36*k*j-(3*j^2+1+36*k*c)
  let z := 828*k^2-(3*j^2+72*k*j+1)
  have hu : Full 3 (81*u^3) := by
    apply full_mul _ (full_pow u _)
    exact full_of_le_full 3 _ (show 3≤4 by decide) (full_pow 3 4)
  refine (four_iff _).mpr ⟨_,_,_,_,hu,full_pow (3*v) 3,full_pow (3*w) 3,full_pow (3*z) 3,?_⟩
  dsimp [u,v,w,z,first]
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [Int.natCast_sub h8,Int.natCast_sub h7,Int.natCast_sub h6,Int.natCast_sub h9]
  push_cast
  have hc' : (c:ℤ)^2 = 240*(k:ℤ)^2+1 := by exact_mod_cast hc
  convert pencil k c j 1 hc' using 1
  ring

theorem family (L : ℕ) :
    ∃ k : ℕ, L<k ∧ ∀ j≤6*k, SumOfRPowerful 3 ((216*k)^3*(first k+j)) := by
  obtain ⟨k,c,hk,hc⟩ := arbitrarily_large L
  exact ⟨k,hk,fun j hj => consecutive k c j (by omega) hc hj⟩

#print axioms pencil
#print axioms step
#print axioms arbitrarily_large
#print axioms consecutive
#print axioms family
end Erdos1107.PellCubes

