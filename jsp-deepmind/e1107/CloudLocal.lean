import FifthShift
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! BD §2：在素数五次幂上平移逆五次幂，并界定不可用末位消去的剩余类数。 -/
namespace Erdos1107.Cloud
open Finset Polynomial
variable {ι : Type*} [DecidableEq ι]

section Ring
variable {R : Type*} [CommRing R]

lemma shifted_inverse {e x y z : R} (he : e^2=0) (h : x*y=1) (hz : (x+e)*z=1) :
    z = y-e*y^2 := by
  have h' : (x+e)*(y-e*y^2) = 1 := by
    calc
      _ = x*y+e*y*(1-x*y)-e^2*y^2 := by ring
      _ = 1 := by rw [h,he]; ring
  calc
    z = ((x+e)*(y-e*y^2))*z := by rw [h',one_mul]
    _ = (x+e)*z*(y-e*y^2) := by ring
    _ = _ := by rw [hz,one_mul]

theorem translated_fifth {e x y z : R} (he : e^2=0) (h : x*y=1) (hz : (x+e)*z=1) :
    z^5 = y^5 - e*5*y^6 := by
  rw [shifted_inverse he h hz]
  calc
    _ = y^5-e*5*y^6+e^2*(10*y^7-10*e*y^8+5*e^2*y^9-e^3*y^10) := by ring
    _ = _ := by rw [he,zero_mul,add_zero]

omit [DecidableEq ι] in
theorem translated_sum (s : Finset ι) {e : R} (he : e^2=0) (x y z c : ι → R)
    (h : ∀ i ∈ s, x i*y i=1) (hz : ∀ i ∈ s, (x i+e)*z i=1) :
    ∑ i ∈ s, c i*(z i)^5 = (∑ i ∈ s, c i*(y i)^5) - e*5*(∑ i ∈ s, c i*(y i)^6) := by
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [translated_fifth he (h i hi) (hz i hi)]
  ring
end Ring

section Field
variable {F : Type*} [Field F]
noncomputable def derNum (s : Finset ι) (b c : ι → F) : F[X] :=
  ∑ i ∈ s, C (c i) * ∏ j ∈ s.erase i, (X+C (b j))^6

lemma der_deg (s : Finset ι) (b c : ι → F) :
    (derNum s b c).natDegree ≤ (s.card-1)*6 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simp [natDegree_pow,card_erase_of_mem hi]

lemma der_nonzero {s : Finset ι} {b c : ι → F} {i : ι}
    (hi : i ∈ s) (hc : c i ≠ 0) (hb : Set.InjOn b s) : derNum s b c ≠ 0 := by
  have h : eval (-(b i)) (derNum s b c) ≠ 0 := by
    unfold derNum
    rw [eval_finsetSum, sum_eq_single_of_mem i hi]
    · rw [eval_mul,eval_C,eval_prod]
      refine mul_ne_zero hc (prod_ne_zero_iff.mpr ?_)
      intro j hj
      obtain ⟨hne,hm⟩ := mem_erase.mp hj
      rw [eval_pow,eval_add,eval_X,eval_C]
      apply pow_ne_zero
      intro e
      exact hne (hb hm hi (by linear_combination e))
    · intro j _ hne
      rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨hne.symm,hi⟩) (by simp),mul_zero]
  intro e
  exact h (by rw [e,eval_zero])

theorem der_eval (s : Finset ι) (b c y : ι → F) (x : F)
    (hy : ∀ i ∈ s, (x+b i)*y i=1) :
    eval x (derNum s b c) = (∑ i ∈ s, c i*(y i)^6) * ∏ i ∈ s, (x+b i)^6 := by
  unfold derNum
  rw [eval_finsetSum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul,eval_C,eval_prod,← s.mul_prod_erase (fun j => (x+b j)^6) hi]
  simp only [eval_pow,eval_add,eval_X,eval_C]
  rw [← mul_assoc, mul_assoc (c i),mul_comm (y i ^ 6),← mul_pow,hy i hi,one_pow,mul_one]

theorem bad_card {s : Finset ι} {b c : ι → F} {i : ι}
    (hi : i ∈ s) (hc : c i ≠ 0) (hb : Set.InjOn b s)
    (bad : Finset F) (h : ∀ x ∈ bad, ∃ y : ι → F,
      (∀ j ∈ s, (x+b j)*y j=1) ∧ ∑ j ∈ s, c j*(y j)^6 = 0) :
    bad.card ≤ (s.card-1)*6 := by
  classical
  apply le_trans _ (der_deg s b c)
  apply le_trans _ (card_roots' _)
  apply le_trans _ (Multiset.toFinset_card_le _)
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,he⟩ := h x hx
  rw [Multiset.mem_toFinset,mem_roots (der_nonzero hi hc hb)]
  change eval x (derNum s b c) = 0
  rw [der_eval s b c y x hy,he,zero_mul]
end Field
#print axioms translated_fifth
#print axioms translated_sum
#print axioms der_nonzero
#print axioms der_eval
#print axioms bad_card
end Erdos1107.Cloud

namespace Erdos1107.Cloud
open Finset
variable {p : ℕ} [Fact (Nat.Prime p)]

theorem last_nonzero (π : ZMod (p^5) →+* ZMod p) (a : ZMod (p^5))
    (hn : π a ≠ 0) : (p : ZMod (p^5))^4*a ≠ 0 := by
  intro e
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at e
  have e' : p^4*p ∣ p^4*a.val := by rw [← pow_succ]; exact e
  have hp : 0 < p^4 := Nat.pow_pos (Fact.out : p.Prime).pos
  have hd := Nat.dvd_of_mul_dvd_mul_left hp e'
  apply hn
  rw [← ZMod.natCast_zmod_val a,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hd

theorem tail_cancel {ι : Type*} (π : ZMod (p^5) →+* ZMod p)
    (s : Finset ι) (x y c : ι → ZMod (p^5)) (z : ZMod (p^5) → ι → ZMod (p^5))
    (h : ∀ i ∈ s, x i*y i=1)
    (hz : ∀ j, ∀ i ∈ s, (x i+(p : ZMod (p^5))^4*j)*z j i=1)
    (hd : π (5*(∑ i ∈ s, c i*(y i)^6)) ≠ 0) :
    ∑ j : ZMod (p^5), ZMod.stdAddChar (∑ i ∈ s, c i*(z j i)^5) = 0 := by
  let a := 5*(∑ i ∈ s, c i*(y i)^6)
  have he : ((p:ZMod (p^5))^4)^2=0 := by
    rw [← pow_mul,show 4*2=5+3 by decide,pow_add,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have eq (j : ZMod (p^5)) :
      ∑ i ∈ s, c i*(z j i)^5 =
      (∑ i ∈ s, c i*(y i)^5)+j*(-((p:ZMod (p^5))^4*a)) := by
    rw [translated_sum s (e:=(p:ZMod (p^5))^4*j) (by rw [mul_pow,he,zero_mul]) x y (z j) c h (hz j)]
    dsimp [a]
    ring
  simp_rw [eq]
  exact RootShift.cancel _ _ (neg_ne_zero.mpr (last_nonzero π _ hd))
#print axioms last_nonzero
#print axioms tail_cancel
end Erdos1107.Cloud
