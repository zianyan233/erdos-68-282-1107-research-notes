import NodeElim
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! 有理矩到两变量整式求积的第一个接口，无正权要求。 -/
namespace Erdos1107.Flow
open NodeFour Finset

def mass (L : List (ℚ×ℚ)) (r : ℕ) (x t : ℚ) : ℚ :=
  (L.map (fun v => v.2*(x+v.1*t)^r)).sum

lemma expansion (L : List (ℚ×ℚ)) (r : ℕ) (x t : ℚ) :
    mass L r x t = ∑ i ∈ range (r+1), seq L i*(t^i*x^(r-i)*(r.choose i:ℚ)) := by
  induction L with
  | nil => simp [mass,seq]
  | cons v s ih =>
    obtain ⟨a,b⟩ := v
    change b*(x+a*t)^r + mass s r x t=_
    rw [ih,add_comm x,add_pow,Finset.mul_sum]
    simp only [seq,add_mul,Finset.sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_pow]
    ring

theorem exact_integral {r : ℕ} {L : List (ℚ×ℚ)}
    (h : ∀ i : ℕ, i≤r → seq L i = 1/((i:ℚ)+1)) (x t : ℚ) :
    (x+t)^(r+1)=x^(r+1)+t*((r:ℚ)+1)*mass L r x t := by
  rw [add_comm x,add_pow,Finset.sum_range_succ',add_comm (x^(r+1)),
     expansion,Finset.mul_sum]
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  apply congrArg (· + x^(r+1))
  apply sum_congr rfl
  intro i hi
  have him := Nat.le_of_lt_succ (mem_range.mp hi)
  have hh : ((r:ℚ)+1)*(r.choose i:ℚ)=((r+1).choose (i+1):ℚ)*((i:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq r i
  rw [h i him,Nat.add_sub_add_right,pow_succ]
  have hn : (i:ℚ)+1≠0 := by positivity
  field_simp
  linear_combination -(t*t^i*x^(r-i))*hh

#print axioms expansion
#print axioms exact_integral
end Erdos1107.Flow
