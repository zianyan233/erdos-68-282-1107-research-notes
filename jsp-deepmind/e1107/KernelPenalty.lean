import Kernel
import Mathlib.Tactic.Linarith

/-! AR/AS 的分层：从原 Full r 抽出坏素数乘积、核、纯 r 次幂；精确指数平衡。 -/
namespace Erdos1107.Surface
open Nat Finset

def bad (r n : ℕ) := n.primeFactors.filter (fun p => n.factorization p % r ≠ 0)
def supportSize (r n : ℕ) := ∏ p ∈ bad r n, p
def twist (r n : ℕ) := ∏ p ∈ bad r n, p^(r+n.factorization p%r)

theorem penalty (r n : ℕ) : (supportSize r n)^(r+1) ∣ twist r n := by
  unfold supportSize twist
  rw [← Finset.prod_pow]
  refine ⟨∏ p ∈ bad r n,p^(n.factorization p%r-1),?_⟩
  rw [← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have := (mem_filter.mp hp).2
  rw [← pow_add, show r+1+(n.factorization p%r-1)=r+n.factorization p%r by omega]

lemma split_order {r e : ℕ} (hr : 0<r) (he : r≤e) :
    e=(if e%r ≠ 0 then r+e%r else 0) + (e/r-(if e%r=0 then 0 else 1))*r := by
  have hq : 1≤e/r := (le_div_iff_mul_le hr).mpr (by simpa)
  have hq' : r≤r*(e/r) := by simpa using Nat.mul_le_mul_left r hq
  have ht := mod_add_div e r
  by_cases hn : e%r=0
  · rw [ite_eq_right (not_not.mpr hn), ite_eq_left hn,Nat.sub_zero,zero_add,mul_comm]; omega
  · rw [ite_eq_left hn,ite_eq_right hn,Nat.sub_mul,one_mul,mul_comm (e/r)]; omega

theorem decomposition {r n : ℕ} (hr : 0<r) (hn : 0<n) (hf : Full r n) :
    ∃ z : ℕ, 0<z ∧ n=twist r n*z^r ∧ (supportSize r n)^(r+1) ≤ twist r n := by
  let z := ∏ p ∈ n.primeFactors,
    p^(n.factorization p/r-(if n.factorization p%r=0 then 0 else 1))
  have he : n=twist r n*z^r := by
    unfold twist bad z
    rw [prod_filter, ← Finset.prod_pow,← prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans ?_
    apply prod_congr rfl
    intro p hp
    have he := ((mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hn.ne').mp (hf p hp)
    conv => lhs; rw [split_order hr he,pow_add,pow_mul]
    split <;> simp
  have hpos : 0<z := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz,zero_pow hr.ne',mul_zero] at he
    omega
  exact ⟨z,hpos,he,
    Nat.le_of_dvd (Nat.pos_of_mul_pos_right (he ▸ hn : 0<twist r n*z^r)) (penalty r n)⟩

theorem two_groups {a b c d e : ℚ} (hab : b ≤ a) (hc : c ≤ a) (hd : d ≤ b) (he : e ≤ b) :
    2*(a+b+c+d+e)≤5*(a+b) := by linarith

theorem balance {r b t : ℚ} (hr : 1≤r) (h₁ : r*t≤r+(r-1)*b)
    (h₂ : 5*r*t≤10*r-2*b) : (5*r-3)*t≤2*(5*r-3)-2 := by
  apply le_of_mul_le_mul_left _ (show 0<r by linarith)
  linear_combination 2*h₁+(r-1)*h₂

theorem balance_rat {r b t : ℚ} (h₁ : t≤1+b) (h₂ : 5*r*t≤10*r-2*b) :
    (5*r+2)*t≤2*(5*r+2)-2 := by linear_combination 2*h₁+h₂

#print axioms penalty
#print axioms decomposition
#print axioms two_groups
#print axioms balance
#print axioms balance_rat
end Erdos1107.Surface
