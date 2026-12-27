import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination

/-! BG §6：r 次幂以及移位 r 次幂生成的代数，其非常数元次数至少 r−1。 -/
namespace Erdos1107.LowDegree
open Polynomial Finset
variable {K : Type*} [Field K] {r : ℕ} {ζ a b : K}

lemma rotate_constant (hz : IsPrimitiveRoot ζ r) (p : K[X])
    (hd : p.natDegree < r) (h : ∀ x : K, p.eval x = p.eval (ζ*x)) :
    p = C (p.eval 1) := by
  let f : Fin r → K := fun i => ζ^i.val
  have hf : Function.Injective f := fun i j hij =>
    Fin.ext (hz.pow_inj i.isLt j.isLt hij)
  have aux (n : ℕ) : p.eval (ζ^n) = p.eval 1 := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ', ← h,ih]
  apply eq_of_natDegree_lt_card_of_eval_eq p _ hf
  · intro i
    rw [eval_C]
    exact aux i.val
  · simpa using hd

lemma swap (ha : a ≠ 0) {ξ : K} (hξ : ξ ≠ ζ) :
    let u := (ξ-1)*b/(a*(ζ-ξ))
    a*(ζ*u)+b=ξ*(a*u+b) := by
  dsimp
  have h := mul_div_cancel₀ ((ξ-1)*b) (mul_ne_zero ha (sub_ne_zero.mpr hξ.symm))
  linear_combination h

lemma inj (hz : ζ ≠ 1) (ha : a ≠ 0) (hb : b ≠ 0) {ξ η : K}
    (hξ : ξ ≠ ζ) (hη : η ≠ ζ)
    (he : (ξ-1)*b/(a*(ζ-ξ))=(η-1)*b/(a*(ζ-η))) : ξ = η := by
  rw [div_eq_div_iff (mul_ne_zero ha (sub_ne_zero.mpr hξ.symm))
      (mul_ne_zero ha (sub_ne_zero.mpr hη.symm))] at he
  have : a*b*(ζ-1)*(ξ-η)=0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
    (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hz)))

theorem lower (hr : 1 < r) (hz : IsPrimitiveRoot ζ r) (ha : a ≠ 0)
    (p : K[X]) (hd : p.natDegree < r-1)
    (h : ∀ x y : K, x^r=y^r → (a*x+b)^r=(a*y+b)^r → p.eval x=p.eval y) :
    p = C (p.eval 1) := by
  apply rotate_constant hz p (by omega)
  have rot (x : K) : x^r=(ζ*x)^r := by rw [mul_pow,hz.pow_eq_one,one_mul]
  by_cases hb : b=0
  · subst b
    intro x
    apply h x _ (rot x)
    rw [add_zero,add_zero,mul_pow,mul_pow,← rot x]
  let S := (range r).erase 1
  let f : S → K := fun i => (ζ^i.val-1)*b/(a*(ζ-ζ^i.val))
  have hi (i : S) : i.val < r := mem_range.mp (mem_erase.mp i.property).2
  have hn (i : S) : ζ^i.val ≠ ζ := by
    intro he
    have hh : ζ^i.val = ζ^1 := he.trans (pow_one ζ).symm
    exact (mem_erase.mp i.property).1 (hz.pow_inj (hi i) hr hh)
  have hf : Function.Injective f := fun i j hij =>
    Subtype.ext (hz.pow_inj (hi i) (hi j)
      (inj (hz.ne_one hr) ha hb (hn i) (hn j) hij))
  have he : p = p.comp (C ζ * X) := by
    apply eq_of_natDegree_lt_card_of_eval_eq p _ hf
    · intro i
      rw [eval_comp,eval_mul,eval_C,eval_X]
      apply h _ _ (rot (f i))
      have hh : a*(ζ*f i)+b=ζ^i.val*(a*f i+b) := swap ha (hn i)
      rw [hh,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,one_mul]
    · have hz0 := hz.ne_zero (by omega)
      rw [natDegree_comp,natDegree_C_mul_X _ hz0,mul_one,max_self,Fintype.card_coe]
      simpa [S,card_erase_of_mem (mem_range.mpr hr)] using hd
  intro x
  have hh := congrArg (eval x) he
  rwa [eval_comp,eval_mul,eval_C,eval_X] at hh

#print axioms rotate_constant
#print axioms swap
#print axioms inj
#print axioms lower
end Erdos1107.LowDegree
