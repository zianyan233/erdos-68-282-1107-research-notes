import Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-! 正四项的整数 AP：一族给原始四立方；另一族容纳连续的商。 -/
namespace Erdos1107.Pencils
open Nat

theorem pencil (p q e t : ℤ) :
    (t^2-p^2-e^2+p*t+q*e)^3 + (t^2-p^2-e^2-p*t-q*e)^3 +
    (q^2+e^2-t^2+q*t+p*e)^3 + (q^2+e^2-t^2-q*t-p*e)^3 =
    2*(q^2-p^2)*(q^4+p^2*q^2+p^4+3*e^2*(q^2+p^2)+6*p*q*e*t) := by
  ring

def first (l : ℕ) : ℕ :=
  let q := 30*l+1
  2*(q^2-1)*((q^2+2)^2+6*q*(10*l))

def gap (l : ℕ) : ℕ :=
  let q := 30*l+1
  12*(q^2-1)*q

lemma gcd2 {x y z w t : ℕ} (h : t*x+w+x+y+2=t*y+z) (ho : x%2=1) :
    ∀ p : ℕ, p.Prime → p ∣ x^3 → p ∣ y^3 → p ∣ z^3 → p ∣ w^3 → False := by
  intro p hp h1 h2 h3 h4
  have hx := hp.dvd_of_dvd_pow h1
  have hy := hp.dvd_of_dvd_pow h2
  have hz := hp.dvd_of_dvd_pow h3
  have hw := hp.dvd_of_dvd_pow h4
  have hleft : p ∣ t*x+w+x+y :=
    dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) hw) hx) hy
  have htot : p ∣ t*x+w+x+y+2 := h.symm ▸ (dvd_add (dvd_mul_of_dvd_right hy t) hz)
  have hp2 := (Nat.dvd_add_iff_right hleft).mpr htot
  have ep : p=2 := (prime_dvd_prime_iff_eq hp prime_two).mp hp2
  subst p
  rw [Nat.mod_eq_zero_of_dvd hx] at ho
  omega

/-- 对任意指定长度 l 给原始的正四立方 AP。变量顺序严格递增；
    无一素数整除所有项。“原始”不等于两两互素。 -/
theorem positive_ap (l j : ℕ) (hj : j<l) :
    0 < gap l ∧ SumOfRPowerful 3 (first l+gap l*j) ∧
    ∃ x y z w : ℕ, 0<x ∧ x<y ∧ y<z ∧ z<w ∧
      x^3+y^3+z^3+w^3=first l+gap l*j ∧
      (∀ p : ℕ, p.Prime → p ∣ x^3 → p ∣ y^3 → p ∣ z^3 → p ∣ w^3 → False) := by
  let q := 30*l+1
  let t := 10*l+j
  let x := t^2-(2+t+q)
  let y := t^2+t+q-2
  let z := q^2-(t^2+q*t)
  let w := q^2+2+q*t-t^2
  have ht : 10≤t := by dsimp [t]; omega
  have hq : 3*t+1≥q := by dsimp [t,q]; omega
  have hq' : 5*t≤2*q := by dsimp [t,q]; omega
  have hx : 2+t+q<t^2 := by nlinarith
  have hy : 2≤t^2+t+q := by omega
  have hz : 2*t^2+t+q+q*t<q^2 := by nlinarith
  have hw : t^2 ≤ q^2+2+q*t := by omega
  have hs : 0<x ∧ x<y ∧ y<z ∧ z<w := by dsimp [x,y,z,w]; omega
  have ho : x%2=1 := by
    have hqodd : q%2=1 := by dsimp [q]; omega
    have he : t^2 % 2=t%2 := by
      rw [pow_two,Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one t with he|he <;> simp [he]
    dsimp [x]
    omega
  have hc : t*x+w+x+y+2=t*y+z := by
    dsimp [x,y,z,w]
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    have h1 := Nat.mul_le_mul_left t hx.le
    have h2 := Nat.mul_le_mul_left t hy
    have he : t*t^2+(q^2+2+q*t)+t^2+(t^2+t+q)+2+t*2+(t^2+q*t) =
        t*(t^2+t+q)+q^2+t*(2+t+q)+t^2+(2+t+q)+2 := by ring
    omega
  have eq : x^3+y^3+z^3+w^3=first l+gap l*j := by
    have hq1 : 1≤q^2 := by omega
    unfold first gap
    change x^3+y^3+z^3+w^3 = 2*(q^2-1)*((q^2+2)^2+6*q*(10*l))+12*(q^2-1)*q*j
    dsimp [x,y,z,w]
    apply Int.ofNat_injective
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [Int.natCast_sub hx.le,Int.natCast_sub hy,Int.natCast_sub (show t^2+q*t≤q^2 by omega),
      Int.natCast_sub hw,Int.natCast_sub hq1]
    dsimp [t]

    ring
  have hg : 0<gap l := by
    change 0<12*(q^2-1)*q
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact ⟨hg,(four_iff _).mpr ⟨_,_,_,_,full_pow x 3,full_pow y 3,
    full_pow z 3,full_pow w 3,eq⟩,x,y,z,w,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,eq,gcd2 hc ho⟩

theorem twist (t a : ℤ) :
    3*(t^2+2*a^2)^3+(22*a^2-2*a*t-t^2)^3+(10*a^2-4*a*t-t^2)^3+
    (18*a^2+6*a*t-t^2)^3 = a^5*(17504*a+1728*t) := by ring

/-- 在一个诸系数均明确的族中，商在整个线性长区间内没有例外。 -/
theorem quotient_interval (h m : ℕ) (h1 : 17504*h≤m) (h2 : m≤19232*h) :
    SumOfRPowerful 3 (27*1728^6*h^5*m) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h1
  let a := 1728*h
  have ht' : t≤a := by dsimp [a]; omega
  have hsq := Nat.pow_le_pow_left ht' 2
  have hmul := Nat.mul_le_mul_left a ht'
  have hv : 2*a*t+t^2≤22*a^2 := by nlinarith
  have hw : 4*a*t+t^2≤10*a^2 := by nlinarith
  have hz : t^2≤18*a^2+6*a*t := by nlinarith
  let u := t^2+2*a^2
  let v := 22*a^2-(2*a*t+t^2)
  let w := 10*a^2-(4*a*t+t^2)
  let z := 18*a^2+6*a*t-t^2
  have hu : Full 3 (81*u^3) := by
    apply full_mul _ (full_pow u _)
    exact full_of_le_full 3 _ (show 3≤4 by decide) (full_pow 3 4)
  apply (four_iff _).mpr
  refine ⟨_,_,_,_,hu,full_pow (3*v) 3,full_pow (3*w) 3,full_pow (3*z) 3,?_⟩
  dsimp [u,v,w,z]
  rw [ht]
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [Int.natCast_sub hv,Int.natCast_sub hw,Int.natCast_sub hz]
  dsimp [a]

  ring

#print axioms pencil
#print axioms positive_ap
#print axioms twist
#print axioms quotient_interval
end Erdos1107.Pencils
