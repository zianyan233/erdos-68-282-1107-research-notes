import PivotEnergy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-! AJ：步长彼此独立的 d 重差分。 -/
namespace Erdos1107.Pivot
open Finset Nat
variable {R : Type*} [CommRing R]

def mixed : List R → (R → R) → R → R
  | [], f, x => f x
  | h::s, f, x => mixed s (fun y=> f (y+h)-f y) x

theorem mixed_expand (s : List R) (f : R → R) (h x : R) :
    mixed (h::s) f x = mixed s f (x+h)-mixed s f x := by
  induction s generalizing f x h with
  | nil => rfl
  | cons v s ih =>
    rw [mixed,ih,ih,ih]
    change mixed (h :: s) f (x+v) - mixed (h :: s) f x = _
    rw [ih,ih]
    rw [show x+v+h=x+h+v by ring]
    ring

theorem mixed_sum {ι : Type*} (s : List R) (f : ι → R → R)
    (A : Finset ι) (c : ι → R) (x : R) :
    mixed s (fun y=>∑ i∈A, c i * f i y) x =
       ∑ i∈A, c i * mixed s (f i) x := by
  induction s generalizing x with
  | nil => rfl
  | cons h s ih =>
    rw [mixed_expand,ih,ih,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mixed_expand,mul_sub]

lemma mixed_subpow (s : List R) (h x : R) (m : ℕ) :
    mixed (h::s) (fun y=>y^m) x =
     ∑ i∈range m, (h^(m-i)*(m.choose i:R)) * mixed s (fun y=>y^i) x := by
  rw [mixed]
  have exp : (fun y : R => (y+h)^m-y^m) =
      fun y : R => ∑ i∈range m, (h^(m-i)*(m.choose i:R))*y^i := by
    funext y
    rw [add_pow,sum_range_succ]
    simp only [Nat.sub_self,pow_zero,choose_self,Nat.cast_one,mul_one,add_sub_cancel_right]
    exact sum_congr rfl fun i _ => by ring
  rw [exp]
  exact mixed_sum s (fun i y => y^i) (range m) (fun i => h^(m-i)*(m.choose i:R)) x

theorem mixed_low (s : List R) {m : ℕ} (hm : m<s.length) (x : R) :
    mixed s (fun y=>y^m) x = 0 := by
  induction s generalizing m with
  | nil => simp at hm
  | cons h s ih =>
    rw [mixed_subpow]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [ih (by simp at hm;omega),mul_zero]

theorem mixed_top (s : List R) (x : R) :
    mixed s (fun y=>y^s.length) x = (s.length.factorial:R)*s.prod := by
  induction s with
  | nil => simp [mixed]
  | cons h s ih =>
    rw [List.length_cons,mixed_subpow,sum_range_succ]
    have hh : (∑ i∈range s.length,
        (h^(s.length+1-i)*((s.length+1).choose i:R))*mixed s (fun y=>y^i) x) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mixed_low s (mem_range.mp hi),mul_zero]
    rw [hh,ih,Nat.choose_succ_self_right,Nat.factorial_succ,List.prod_cons]
    rw [Nat.add_sub_cancel_left,pow_one]
    push_cast
    ring

theorem mixed_poly (s : List R) (c : ℕ → R) (x : R) :
    mixed s (fun y => ∑ i∈range (s.length+1), c i*y^i) x =
      c s.length*(s.length.factorial:R)*s.prod := by
  rw [mixed_sum s (fun i y => y^i),sum_range_succ]
  rw [sum_eq_zero (fun i hi => by rw [mixed_low s (mem_range.mp hi),mul_zero]),
    zero_add,mixed_top,mul_assoc]

#print axioms mixed_expand
#print axioms mixed_low
#print axioms mixed_top
#print axioms mixed_poly
end Erdos1107.Pivot
