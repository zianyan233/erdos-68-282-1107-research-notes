import Local
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
/-! 数字代价是原问题的必要条件（无排序、正性或互异假设）。 -/
namespace Erdos1107.Cost
open Nat Finset

def s (p n : ℕ) := (Nat.digits p n).sum

@[simp] lemma s_zero (p : ℕ) : s p 0=0 := by simp [s]

private def floors (p n k : ℕ) := ∑ i ∈ range k, n/p^i.succ

private lemma floors_mono (p n : ℕ) {i j : ℕ} (h : i≤j) : floors p n i ≤ floors p n j := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

lemma s_add_le (p a b : ℕ) : s p (a+b) ≤ s p a+s p b := by
  let k := (log p (a+b)).succ
  have hf : floors p a (log p a).succ + floors p b (log p b).succ ≤ floors p (a+b) k := by
    refine le_trans (Nat.add_le_add (floors_mono p a (show (log p a).succ ≤ k from
      Nat.succ_le_succ (log_mono_right (Nat.le_add_right _ _))))
      (floors_mono p b (show (log p b).succ ≤ k from
        Nat.succ_le_succ (log_mono_right (Nat.le_add_left _ _))))) ?_
    unfold floors
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => Nat.div_add_div_le_add_div
  have g := Nat.mul_le_mul_left (p-1) hf
  unfold floors k at g
  rw [mul_add, sub_one_mul_sum_log_div_pow_eq_sub_sum_digits,
    sub_one_mul_sum_log_div_pow_eq_sub_sum_digits,
    sub_one_mul_sum_log_div_pow_eq_sub_sum_digits] at g
  have l := digit_sum_le p (a+b)
  unfold s
  omega

lemma s_pow (p i : ℕ) (hp : 1<p) : s p (p^i) ≤ 1 := by
  unfold s
  have e := Nat.digits_base_pow_mul (k:=i) hp (show 0<1 by decide)
  rw [mul_one] at e
  rw [e,List.sum_append]
  simpa using digit_sum_le p 1

private lemma support {r x : ℕ} (hr : 0<r) (h : Full r x) (hx : x<7^r)
    (h6 : ¬ 6^r ∣ x) (h1 : x≠1) :
    ∃ p i, (p=2 ∨ p=3 ∨ p=5) ∧ x=p^r*p^i := by
  have x0 : x≠0 := by intro h0; exact h6 (by simp [h0])
  have f (p : ℕ) (hp : p.Prime) (hd : p∣x) : p^r ∣ x :=
    h p (mem_primeFactors.mpr ⟨hp,hd,x0⟩)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
  have dp := f p hp hd
  have pl : p<7 := (Nat.pow_lt_pow_iff_left hr.ne').mp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero x0) dp).trans_lt hx)
  have small : p=2 ∨ p=3 ∨ p=5 := by
    have u : ∀ a : Fin 7, a.val.Prime → a.val=2 ∨ a.val=3 ∨ a.val=5 := by decide
    exact u ⟨p,pl⟩ hp
  have unique : ∀ {q}, Nat.Prime q → q∣x → q=p := by
    intro q hq hqd
    by_contra ne
    have cop := (coprime_primes hp hq).mpr (Ne.symm ne)
    have d := (cop.pow r r).mul_dvd_of_dvd_of_dvd dp (f q hq hqd)
    rw [← mul_pow] at d
    have pq := (Nat.pow_lt_pow_iff_left hr.ne').mp
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero x0) d).trans_lt hx)
    have lq := hq.two_le
    have e : p*q=6 := by
      rcases small with rfl|rfl|rfl <;> omega
    rw [e] at d
    exact h6 d
  have e := Nat.eq_prime_pow_of_unique_prime_dvd x0 unique
  have le : r ≤ x.primeFactorsList.length :=
    (Nat.pow_le_pow_iff_right hp.one_lt).mp
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero x0) dp).trans e.le)
  refine ⟨p,x.primeFactorsList.length-r,small,?_⟩
  rw [← pow_add,Nat.add_sub_of_le le]
  exact e

def value (r c a b d f : ℕ) := c+2^r*a+3^r*b+5^r*d+6^r*f
def bill (c a b d : ℕ) := c+s 2 a+s 3 b+s 5 d

private theorem compress {r : ℕ} (hr : 0<r) (l : List ℕ)
    (hf : ∀ x ∈ l, Full r x) (hu : l.sum < 7^r) :
    ∃ c a b d f, l.sum = value r c a b d f ∧ bill c a b d ≤ l.length := by
  induction l with
  | nil => exact ⟨0,0,0,0,0,by simp [value,bill]⟩
  | cons x l ih =>
    rw [List.sum_cons] at hu ⊢
    obtain ⟨c,a,b,d,f,e,hb⟩ := ih (fun y h => hf y (by simp [h])) (by omega)
    have hx := hf x (by simp)
    rw [List.length_cons,e]
    unfold bill at hb ⊢
    by_cases h6 : 6^r∣x
    · obtain ⟨u,rfl⟩ := h6
      exact ⟨c,a,b,d,f+u,by unfold value; ring,by omega⟩
    by_cases h1 : x=1
    · exact ⟨c+1,a,b,d,f,by rw [h1]; unfold value; ring,by omega⟩
    obtain ⟨p,i,hp,hi⟩ := support hr hx (by omega) h6 h1
    rw [hi]
    rcases hp with rfl|rfl|rfl
    · have := s_add_le 2 a (2^i)
      have := s_pow 2 i (by decide)
      exact ⟨c,a+2^i,b,d,f,by unfold value; ring,by omega⟩
    · have := s_add_le 3 b (3^i)
      have := s_pow 3 i (by decide)
      exact ⟨c,a,b+3^i,d,f,by unfold value; ring,by omega⟩
    · have := s_add_le 5 d (5^i)
      have := s_pow 5 i (by decide)
      exact ⟨c,a,b,d+5^i,f,by unfold value; ring,by omega⟩

theorem necessary {r n : ℕ} (hr : 0<r) (hn : n<7^r) (h : SumOfRPowerful r n) :
    ∃ c a b d f, n = value r c a b d f ∧ bill c a b d ≤ r+1 := by
  obtain ⟨l,hl,hf,rfl⟩ := h
  obtain ⟨c,a,b,d,f,e,g⟩ := compress hr l hf hn
  exact ⟨c,a,b,d,f,e,g.trans hl⟩

#print axioms s_add_le
#print axioms necessary
end Erdos1107.Cost
