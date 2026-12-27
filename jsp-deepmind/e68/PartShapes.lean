import PartDiagonal
import Mathlib.Data.Nat.Choose.Multinomial

namespace E68.Part
open Finset
noncomputable section
set_option maxHeartbeats 1050000

def shapes (l n : ℕ) := (Icc l n).powerset.filter (fun I => total I = n)
def dil (p : ℕ) (I : Finset ℕ) := I.image (fun t => p*t)
def factnum (I : Finset ℕ) := Nat.multinomial I (fun i => i)
def sig (a b : ℤ) (I : Finset ℕ) := (-1:ℤ)^I.card*(a+b*I.card)
def plane (l n : ℕ) (a b : ℤ) := ∑ I ∈ shapes l n,sig a b I * factnum I

theorem mem_shapes {l n : ℕ} {I : Finset ℕ} :
    I ∈ shapes l n ↔ total I = n ∧ ∀ i ∈ I,l ≤ i := by
  rw [shapes,mem_filter,mem_powerset]
  constructor
  · exact fun ⟨hs,he⟩ => ⟨he,fun i hi => (mem_Icc.mp (hs hi)).1⟩
  · rintro ⟨he,hl⟩
    refine ⟨?_,he⟩
    intro i hi
    have hh : i ≤ total I := single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) hi
    exact mem_Icc.mpr ⟨hl i hi,hh.trans he.le⟩

theorem dil_inj {p : ℕ} (hp : 0 < p) : Function.Injective (fun t => p*t) :=
  fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he

theorem back_dil {p : ℕ} (hp : 0 < p) (I : Finset ℕ) :
    (dil p I).image (fun t => t/p) = I := by
  rw [dil,image_image]
  simp [Function.comp_def,Nat.mul_div_cancel_left _ hp]

theorem dil_injective {p : ℕ} (hp : 0 < p) : Function.Injective (dil p) := by
  intro I J e
  simpa only [back_dil hp] using congrArg (Finset.image (fun t : ℕ => t/p)) e

theorem total_dil {p : ℕ} (hp : 0 < p) (I : Finset ℕ) : total (dil p I) = p * total I := by
  rw [total,dil,sum_image (dil_inj hp).injOn,total,mul_sum]

theorem sig_dil {p : ℕ} (hp : 0 < p) (a b : ℤ) (I : Finset ℕ) :
    sig a b (dil p I) = sig a b I := by
  rw [sig,sig,dil,card_image_of_injective I (dil_inj hp)]

theorem mult_sub {I : Finset ℕ} (f : ℕ → ℕ) :
    Nat.multinomial univ (fun i : I => f i) = Nat.multinomial I f := by
  rw [Nat.multinomial,Nat.multinomial]
  change ((∑ i ∈ I.attach, f i.val).factorial / (∏ i ∈ I.attach,(f i.val).factorial)) = _
  rw [sum_attach I f,prod_attach I (fun i => (f i).factorial)]

theorem mult_dil {p : ℕ} (hp : 0 < p) (I : Finset ℕ) :
    factnum (dil p I) = Nat.multinomial univ (fun i : I => p*i.val) := by
  rw [factnum,mult_sub (I:=I) (fun i => p*i),Nat.multinomial,Nat.multinomial,
    dil,sum_image (dil_inj hp).injOn,prod_image (dil_inj hp).injOn]

theorem dil_image {p : ℕ} (hp : p.Prime) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) :
    (shapes 1 n).image (dil p) = (shapes l (p*n)).filter (fun I => ∀ i ∈ I,p ∣ i) := by
  ext I
  rw [mem_image,mem_filter,mem_shapes]
  constructor
  · rintro ⟨J,hJ,rfl⟩
    obtain ⟨hh,ht⟩ := mem_shapes.mp hJ
    refine ⟨⟨by rw [total_dil hp.pos,hh],?_⟩,?_⟩
    · intro i hi
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hi
      exact hlp.trans (Nat.le_mul_of_pos_right _ (ht t ht'))
    · intro i hi
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hi
      exact dvd_mul_right _ _
  · rintro ⟨⟨he,ht⟩,hd⟩
    let J := I.image (fun i => i/p)
    have hj : dil p J = I := by
      rw [dil];unfold J
      rw [image_image]
      exact (image_congr (g:=id) (fun i hi => Nat.mul_div_cancel' (hd i hi))).trans image_id
    refine ⟨J,mem_shapes.mpr ⟨?_,?_⟩,hj⟩
    · exact Nat.eq_of_mul_eq_mul_left hp.pos ((total_dil hp.pos J).symm.trans (hj ▸ he))
    · intro j hj'
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hj'
      have h := Nat.mul_div_cancel' (hd t ht')
      by_contra! hx
      rw [show t/p = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx),Nat.mul_zero] at h
      have := ht t ht';omega

end
#print axioms mult_dil
#print axioms dil_image
end E68.Part
