import TwoHeads

/-! 两个四次根的中心碰撞关系消去全部未知合模公因数。 -/
namespace Erdos1107.Heads
open Nat

variable {r b y : ℕ}

lemma complement {a b n : ℕ} (hd : n ∣ a+b) (hc : n.Coprime b) : n.Coprime a := by
  apply Nat.coprime_of_dvd
  intro p hp hn ha
  exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hn))
    ((Nat.dvd_add_right ha).mp (hn.trans hd))

lemma m_unit (hc : (A r b).Coprime b) (h2 : 2 ∣ A r b*b)
    (h3 : Coprime 3 (A r b*b)) : Coprime (6*(A r b*b)) (M r b) := by
  have e : M r b+3*b^2=A r b^2 := by unfold M A;ring
  have u : (A r b).Coprime (M r b) := by
    have v := (h3.of_dvd_right (dvd_mul_right _ _)).symm.mul_right (hc.pow_right 2)
    exact complement (by rw [e];exact dvd_pow_self _ (by decide : 2≠0)) v
  have v : b.Coprime (M r b) := by
    rw [←Nat.coprime_add_iff_left (show b ∣ 3*b^2 from
      dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _),e]
    exact hc.symm.pow_right 2
  have h : Coprime 3 (M r b) := by
    rw [←Nat.coprime_add_iff_left (dvd_mul_right 3 (b^2)),e]
    exact (h3.of_dvd_right (dvd_mul_right _ _)).pow_right 2
  exact (((u.mul_left v).of_dvd_left h2).mul_left h).mul_left (u.mul_left v)

lemma square_data {m f g x a d : ℕ} (hm : Coprime (6*x) m) (h2 : 2 ∣ x)
    (h1 : f+m=6*x) (h3 : g=m+6*x)
    (ha : a+f*g=32*x^2) (hd : d^2=a+16*x^2) :
    Coprime f g ∧ Coprime (4*x) a ∧ Coprime (4*x) d ∧
      Coprime (f*g) a ∧ Coprime (f*g) d ∧ Coprime (6*x) (f*g) := by
  have h6 : x ∣ 6*x := dvd_mul_left _ _
  have hf : Coprime (6*x) f := by
    have h : Coprime f (f+m) := by
      rw [coprime_self_add_right]
      exact (coprime_add_self_left.mp (h1.symm ▸ hm : Coprime (f+m) m))
    exact h1 ▸ h.symm
  have hg : Coprime (6*x) g := by rw [h3,coprime_add_self_right];exact hm
  have hu := hf.mul_right hg
  have hv := hu.of_dvd_left h6
  have h2' := hv.of_dvd_left h2
  have hfg : Coprime f g := by
    rw [← Nat.coprime_add_iff_left (dvd_refl f),h3,show m+6*x+f=2*(6*x) by omega]
    exact ((hf.of_dvd_left (h2.trans h6)).mul_left hf).symm
  have u : Coprime (4*x) a := by
    exact complement (by rw [ha];exact ⟨8*x, by ring⟩)
      ((h2'.pow_left 2).mul_left hv)
  have v : Coprime (4*x) (d^2) := by
    rw [hd,Nat.coprime_add_iff_left (show 4*x ∣ 16*x^2 from ⟨4*x,by ring⟩)]
    exact u
  have u' : Coprime (f*g) a := by
    rw [←Nat.coprime_add_iff_left (dvd_refl (f*g)),ha]
    exact (h2'.symm.pow_right 5).mul_right (hv.symm.pow_right 2)
  have v' : Coprime (f*g) (d^2) := by
    rw [←Nat.coprime_add_iff_left (dvd_refl (f*g)),hd,show a+16*x^2+f*g=48*x^2 by
        rw [add_right_comm,ha];ring]
    have h48 : Coprime (f*g) 48 :=
      (hu.symm.of_dvd_right (dvd_mul_right _ _)).mul_right (h2'.symm.pow_right 3)
    exact h48.mul_right (hv.symm.pow_right _)
  exact ⟨hfg,u,(coprime_pow_right_iff (by decide : 0<2) _ _).mp v,u',
    (coprime_pow_right_iff (by decide : 0<2) _ _).mp v',hu⟩


lemma invertible (hy : y+r^2=12*b^2) (hc : (A r b).Coprime b)
    (h2 : 2 ∣ A r b*b) (h3 : Coprime 3 (A r b*b)) :
    Coprime y (V r b) ∧ Coprime (K r b) (W r b y) ∧
      ∀ j : ℕ, V r b ∣ j → y ∣ j+3 → Coprime (S r b j) (W r b y) := by
  obtain ⟨_,_,e1,e2,_,_,e3,e4⟩ := geom r b y hy
  obtain ⟨hv,hr,hd,hr',hd',hu⟩ := square_data (m_unit hc h2 h3) h2 e1 e2 e3 e4
  have hrw := hr.mul_left hr'
  have hdw := hd.mul_left hd'
  have h3w : Coprime 3 (W r b y) := ((by decide : Coprime 3 4).mul_right h3).mul_right
    (hu.of_dvd_left (dvd_mul_of_dvd_left (by decide : 3∣6) _))
  refine ⟨hv,((h3w.pow_left 2).mul_left hdw.symm).mul_left (hrw.symm.pow_left 2),?_⟩
  intro j hV hY
  have hz : Coprime (W r b y) (3*L r b*Q r b) := by
    rw [mul_assoc]
    exact h3w.symm.mul_right (hrw.of_dvd_right (show L r b*Q r b ∣ R r b from
      ⟨r*P r b,by unfold R;ring⟩))
  have hz' : Coprime (W r b y) (3*r*P r b) := by
    rw [mul_assoc]
    exact h3w.symm.mul_right (hrw.of_dvd_right ⟨L r b*Q r b,by unfold R;ring⟩)
  rw [Nat.coprime_comm]
  unfold W
  refine Nat.Coprime.mul_left ?_ (Nat.Coprime.mul_left ?_ ?_)
  · unfold S
    rw [Nat.coprime_add_mul_left_right]
    exact hz.of_dvd_left (dvd_mul_right _ _)
  · rw [show S r b j=3*r*P r b+4*(A r b*b)*(j+3) by unfold S A L Q P;ring,
      Nat.coprime_add_iff_left (dvd_mul_of_dvd_right hY _)]
    exact hz'.of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  · unfold S
    rw [Nat.coprime_add_iff_left (dvd_mul_of_dvd_right hV _)]
    exact hz.of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

#print axioms complement
#print axioms m_unit
#print axioms square_data
#print axioms invertible
end Erdos1107.Heads
