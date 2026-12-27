import CoupledLayer
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Prime.Infinite
namespace E68.Coupled
open Finset
noncomputable section
set_option maxHeartbeats 1450000

def regular (p : ℕ) (x : ℚ) := ∃ a b : ℤ, ¬ (p:ℤ) ∣ b ∧ x*b=a

variable {p : ℕ} {x y : ℚ}

theorem regular.num (hp : p.Prime) (x : ℤ) : regular p (x:ℚ) := by
  refine ⟨x,1,?_,by simp⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one

theorem regular.nat (hp : p.Prime) (x : ℕ) : regular p (x:ℚ) := by
  simpa using regular.num hp x

theorem regular.zero (hp : p.Prime) : regular p 0 := by simpa using regular.nat hp 0

theorem regular.add (h : regular p x) (hp : p.Prime) (k : regular p y) :
    regular p (x+y) := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,d,hc,hd⟩ := k
  refine ⟨a*d+c*b,b*d,?_,?_⟩
  · exact mt ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd) (not_or.mpr ⟨ha,hc⟩)
  · push_cast
    linear_combination (d:ℚ)*hb+(b:ℚ)*hd

theorem regular.mul (h : regular p x) (hp : p.Prime) (k : regular p y) :
    regular p (x*y) := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,d,hc,hd⟩ := k
  refine ⟨a*c,b*d,?_,?_⟩
  · exact mt ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd) (not_or.mpr ⟨ha,hc⟩)
  · push_cast
    rw [←hb,←hd];ring

theorem regular.neg (h : regular p x) : regular p (-x) := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨-a,b,ha,by rw [neg_mul,hb,Int.cast_neg]⟩

theorem regular.pow (h : regular p x) (hp : p.Prime) (m : ℕ) : regular p (x^m) := by
  induction m with
  | zero => simpa using regular.nat hp 1
  | succ m ih => rw [pow_succ];exact ih.mul hp h

theorem regular.sigma {α : Type} {f : α → ℚ} (hp : p.Prime) (s : Finset α)
    (h : ∀ a ∈ s, regular p (f a)) : regular p (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact regular.zero hp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add hp (ih (fun b hb => h b (mem_insert_of_mem hb)))

theorem regular.den (h : x.den < p) : regular p x := by
  refine ⟨x.num,x.den,?_,?_⟩
  · intro hd
    exact not_le.mpr h (Nat.le_of_dvd x.den_pos (by exact_mod_cast hd))
  · push_cast; exact Rat.mul_den_eq_num _

theorem regular.inv (hx : x ≠ 0) (h : x.num.natAbs < p) : regular p x⁻¹ := by
  refine ⟨x.den,x.num,?_,?_⟩
  · intro hd
    have ht : 0 < x.num.natAbs := Int.natAbs_pos.mpr (by simpa using hx)
    exact not_le.mpr h (Nat.le_of_dvd ht (by simpa using Int.natAbs_dvd_natAbs.mpr hd))
  · push_cast
    rw [←Rat.mul_den_eq_num,inv_mul_cancel_left₀ hx]

theorem regular.inv_fact (hp : p.Prime) {m : ℕ} (hm : m < p) :
    regular p ((m.factorial:ℚ)⁻¹) := by
  refine ⟨1,m.factorial,?_,?_⟩
  · exact_mod_cast (mt hp.dvd_factorial.mp (not_le.mpr hm))
  · push_cast;exact inv_mul_cancel₀ (by positivity)

theorem pole (hp : p.Prime) : ¬ regular p ((p:ℚ)⁻¹) := by
  rintro ⟨a,b,ha,hb⟩
  apply ha
  refine ⟨a,?_⟩
  have hh : (b:ℚ) = p*(a:ℚ) := by
    rw [←hb,mul_inv_cancel_left₀ (by exact_mod_cast hp.ne_zero)]
  exact_mod_cast hh

#print axioms regular.sigma
#print axioms regular.inv
#print axioms pole
end
end E68.Coupled
