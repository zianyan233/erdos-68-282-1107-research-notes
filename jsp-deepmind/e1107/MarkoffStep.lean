import Local
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

/-! 四正立方的奇素数分母下降：在整数上同时约掉一层。 -/
namespace Erdos1107.Descent

def form (H A B C : ℤ) := H*(A^2+B^2+C^2)+2*A*B*C
def tight (H A : ℤ) := -H<A ∧ A<H ∧ Odd A

theorem smaller {H A B C : ℤ} (hH : 0 < H) (hc : tight H C) (hf : form H A B C < H^3) :
    -H < A ∧ A < H := by
  have hp : 0 < (H-C)*(H+C) := mul_pos (by linarith only [hc.2.1]) (by linarith only [hc.1])
  have h1 : (H-C)*(H+C)*(A^2-H^2) < 0 := by
    unfold form at hf
    nlinarith only [mul_lt_mul_of_pos_left hf hH,sq_nonneg (H*B+A*C)]
  have h2 : A^2 < H^2 := by
    by_contra! h
    exact (not_le.mpr h1) (mul_nonneg hp.le (sub_nonneg.mpr h))
  constructor
  · by_contra! h
    nlinarith only [h2,mul_nonneg (show 0 ≤ -H-A by linarith only [h])
      (show 0 ≤ H-A by linarith only [h,hH])]
  · by_contra! h
    nlinarith only [h2,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A+H by linarith only [h,hH])]

theorem change {H A B C L : ℤ} (he : B*C = H*L) :
    form H (-A-2*L) B C = form H A B C := by
  unfold form
  linear_combination (-4*A-4*L)*he

theorem tight.no_dvd {H A : ℤ} (ha : tight H A) : ¬ H ∣ A := by
  intro hd
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    have := ha.1
    have := ha.2.1
    omega)
  exact Int.not_odd_zero (hz ▸ ha.2.2)

theorem split {p H B C : ℤ} {k : ℕ} (hp : Prime p) (he : H=p^k)
    (hb : tight H B) (hc : tight H C) (hbc : H ∣ B*C) : p ∣ B ∧ p ∣ C := by
  subst H
  exact ⟨by_contra fun h => hc.no_dvd (hp.pow_dvd_of_dvd_mul_left k h hbc),
    by_contra fun h => hb.no_dvd (hp.pow_dvd_of_dvd_mul_right k h hbc)⟩

theorem pivot {p H A B C : ℤ} {k : ℕ}
    (hp : Prime p) (hp2 : 2 < p) (he : H=p^k) (hH : 0 < H)
    (ha : tight H A) (hb : tight H B) (hc : tight H C)
    (hu : ¬ p ∣ A) (hf : form H A B C < H^3) (hd : H*p ∣ form H A B C) :
    ∃ X, tight H X ∧ form H X B C = form H A B C ∧ p ∣ X ∧ p ∣ B ∧ p ∣ C := by
  have hbc : H ∣ B*C := by
    have h : H ∣ 2*(A*(B*C)) := by
      rw [show 2*(A*(B*C))=form H A B C-H*(A^2+B^2+C^2) by unfold form;ring]
      exact dvd_sub ((dvd_mul_right H p).trans hd) (dvd_mul_right ..)
    have h2 : ¬ p ∣ 2 := fun h => (not_le.mpr hp2) (Int.le_of_dvd (by decide) h)
    rw [he] at h ⊢
    exact hp.pow_dvd_of_dvd_mul_left k hu (hp.pow_dvd_of_dvd_mul_left k h2 h)
  obtain ⟨db,dc⟩ := split hp he hb hc hbc
  obtain ⟨L,hL⟩ := hbc
  have hchange := change (A:=A) hL
  have hs := smaller (A:=-A-2*L) (B:=B) hH hc (hchange.trans_lt hf)
  have ho : Odd (-A-2*L) := ha.2.2.neg.sub_even (even_two_mul L)
  refine ⟨_,⟨hs.1,hs.2,ho⟩,hchange,?_,db,dc⟩
  have h3 : p ∣ A^2+B^2+C^2+2*A*L := by
    apply Int.dvd_of_mul_dvd_mul_left hH.ne'
    rw [show H*(A^2+B^2+C^2+2*A*L)=form H A B C by
      unfold form; linear_combination -2*A*hL]
    exact hd
  have h4 : p ∣ A*(-A-2*L) := by
    rw [show A*(-A-2*L)=B*B+C*C-(A^2+B^2+C^2+2*A*L) by ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left db B) (dvd_mul_of_dvd_left dc C)) h3
  exact (hp.dvd_or_dvd h4).resolve_left hu

#print axioms smaller
#print axioms change
#print axioms tight.no_dvd
#print axioms split
#print axioms pivot
end Erdos1107.Descent
