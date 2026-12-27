import FreeFifth
/-! 三个正三重数的仿射区间证书；均用原义 Nat.Full。 -/
namespace Erdos1107.Flex.Flat
open Nat

def Triple (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ Full 3 x ∧ Full 3 y ∧ Full 3 z ∧ x+y+z=n

def Strip (L F S : ℕ) : Prop :=
  ∀ H T : ℕ, 0<H → L*H≤T → T≤(L+1)*H → T ≡ F*H [MOD S] → Triple (H^5*T)

lemma posQuad {x y a b d c P : ℤ} (hx : 0≤x) (hy : 0≤y) (h : 0<x+y)
    (ha : 0<a) (hb : 0≤b) (hd : 0<d) (hc : 0<c)
    (he : c*P=a*x^2+b*x*y+d*y^2) : 0<P := by
  have hxy := mul_nonneg (mul_nonneg hb hx) hy
  apply pos_of_mul_pos_right _ hc.le
  rw [he]
  rcases lt_or_eq_of_le hx with hx|hx
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos ha (pow_pos hx _)) hxy)
      (mul_nonneg hd.le (sq_nonneg _))
  · have hy' : 0<y := by omega
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ha.le (sq_nonneg _)) hxy)
      (mul_pos hd (pow_pos hy' _))

lemma cubeTriple {a b c H T : ℕ} {x y z : ℤ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : (a:ℤ)*x^3+(b:ℤ)*y^3+(c:ℤ)*z^3=(H:ℤ)^5*T) : Triple (H^5*T) := by
  have h1 : 0<x.toNat := by omega
  have h2 : 0<y.toNat := by omega
  have h3 : 0<z.toNat := by omega
  refine ⟨a*x.toNat^3,b*y.toNat^3,c*z.toNat^3,by positivity,by positivity,by positivity,
    full_mul fa (full_pow _ _),full_mul fb (full_pow _ _),full_mul fc (full_pow _ _),?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le,Int.toNat_of_nonneg hz.le]
  exact he

lemma tailFour {W H T U m : ℕ} (ht : Triple (H^5*T)) (hH : 0<H)
    (hw : 0<W) (hf : Full 3 W) (hu : 0<U) (hg : Full 3 (H^5*U))
    (he : m=U+W*T) : PositiveFour (H^5*m) := by
  obtain ⟨x,y,z,hx,hy,hz,fx,fy,fz,e⟩ := ht
  refine ⟨W*x,W*y,W*z,H^5*U,by positivity,by positivity,by positivity,by positivity,
    full_mul hf fx,full_mul hf fy,full_mul hf fz,hg,?_⟩
  rw [←mul_add,←mul_add,e,he]
  ring

#print axioms posQuad
#print axioms cubeTriple
#print axioms tailFour
end Erdos1107.Flex.Flat
