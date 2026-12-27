import ContactPivot

/-! 模 n 的数据：横向两个二次根消失，最后一个线性式可逆。 -/
namespace Erdos1107.Contact
variable {n : ℕ} {k b : ℚ} {v w : ZMod n}

def C (m k b : ℚ) := -m*k/(a k b)^2
def P (m k b : ℚ) := -m*k*L k b
def Q (m k b : ℚ) := m*k*G k b
def d (k b : ℚ) := k*(b+1-k)

lemma simple_coeff (hk : Red n k 1) (hb : Red n b v) :
    Red n (d k b) v ∧ Red n (a k b) (A₀ v) ∧ Red n (q k b) (Q₀ v) ∧
    Red n (e k b) (E₀ v) ∧ Red n (f k b) (K₀ v) := by
  refine ⟨?_,(Red.one.sub (Red.lit5.mul hk)).add (Red.lit6.mul hb),
    (hb.add Red.one).mul (hb.sub hk),
    (hb.sub hk).mul (((hk.add Red.one).mul hb).sub (hk.mul (hk.sub Red.one))),?_⟩
  · simpa [d] using hk.mul ((hb.add Red.one).sub hk)
  exact ((((hk.add Red.one).mul (hb.pow 3)).sub
    ((Red.lit3.mul (hk.pow 2)).mul (hb.pow 2))).add
      (((Red.lit3.mul (hk.pow 2)).mul (hk.sub Red.one)).mul hb)).sub
        ((hk.pow 2).mul ((hk.sub Red.one).pow 2))

lemma reduce_ratios (hk : Red n k 1) (hb : Red n b (B₀ w))
    (hu : IsUnit (A₀ (B₀ w))) (ha : a k b≠0) (m : ℕ) (hm : m.Coprime n) :
    ∃ c l g : ZMod n, Red n (C m k b) c ∧ IsUnit c ∧
      Red n (P m k b) l ∧ Red n (Q m k b) g ∧
        (IsUnit (J₀ w) → IsUnit (w*l-g)) := by
  obtain ⟨_,ha',hq,he,hf⟩ := simple_coeff hk hb
  let A := A₀ (B₀ w)
  let u := (A^2)⁻¹
  let i := A⁻¹
  have hv : A*i=1 := ZMod.mul_inv_of_unit _ hu
  have hv' : A^2*u=1 := ZMod.mul_inv_of_unit _ (hu.pow 2)
  have hu' : IsUnit u := isUnit_of_mul_isUnit_right (show IsUnit (A^2*u) by rw [hv'];simp)
  let l := 3*(E₀ (B₀ w)-(Q₀ (B₀ w))^2*i)
  let g := K₀ (B₀ w)-(Q₀ (B₀ w))^3*u
  have hl : Red n (L k b) l := by
    unfold L
    rw [div_eq_mul_inv]
    exact Red.lit3.mul (he.sub ((hq.pow _).mul (ha'.inv ha hu)))
  have hg : Red n (G k b) g := by
    unfold G
    rw [div_eq_mul_inv]
    exact hf.sub ((hq.pow _).mul ((ha'.pow _).inv (pow_ne_zero _ ha) (hu.pow 2)))
  have hmu := (ZMod.isUnit_iff_coprime _ _).mpr hm
  refine ⟨-(m:ZMod n)*1*u,-(m:ZMod n)*1*l,(m:ZMod n)*1*g,?_,?_,
    (((Red.nat m).neg.mul hk).mul hl),(((Red.nat m).mul hk).mul hg),?_⟩
  · unfold C
    rw [div_eq_mul_inv]
    exact ((Red.nat m).neg.mul hk).mul ((ha'.pow _).inv (pow_ne_zero _ ha) (hu.pow 2))
  · simpa using hmu.neg.mul hu'
  intro hj
  have ht : (w*(-(m:ZMod n)*1*l)-(m:ZMod n)*1*g)*A^2= -(m:ZMod n)*J₀ w := by
    dsimp only [l,g,J₀]
    change _ = -(m:ZMod n)*(3*(E₀ (B₀ w)*A^2-Q₀ (B₀ w)^2*A)*w+
      K₀ (B₀ w)*A^2-Q₀ (B₀ w)^3)
    linear_combination 3*m*w*Q₀ (B₀ w)^2*A*hv + m*Q₀ (B₀ w)^3*hv'
  exact isUnit_of_mul_isUnit_left (ht.symm ▸ hmu.neg.mul hj)

lemma zero_roots (hk : Red n k 1) (hb : Red n b (B₀ w)) (H Z : ℕ)
    (hZ : w*(Z:ZMod n)= -(H:ZMod n)) :
    Red n (x b H (-(Z:ℚ))) 0 ∧ Red n (y k b H (-(Z:ℚ))) 0 := by
  have hd := (simple_coeff hk hb).1
  have h := Red.nat (n:=n) H
  have z := (Red.nat (n:=n) Z).neg
  have ex : (H:ZMod n)^2+H*(-(Z:ZMod n))+B₀ w*(-(Z:ZMod n))^2=0 := by
    unfold B₀
    linear_combination (-w*Z+H-Z)*hZ
  exact ⟨ex ▸ ((h.pow 2).add (h.mul z)).add (hb.mul (z.pow 2)),
    by simpa only [one_mul,ex,y,d] using
      ((h.pow 2).add ((hk.mul h).mul z)).add (hd.mul (z.pow 2))⟩

#print axioms simple_coeff
#print axioms reduce_ratios
#print axioms zero_roots
end Erdos1107.Contact
