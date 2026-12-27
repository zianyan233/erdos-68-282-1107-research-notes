import SparseMod
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity

/-! 非零整商数 o(m)，用分块阶乘不等式证明，不用 Stirling。 -/
namespace E68.Sparse
open Nat Finset Filter
set_option maxHeartbeats 650000

def active (m : ℕ) := (range (m+1)).filter (fun n => small m n ≠ 0)
def layer (m n : ℕ) := m/(n+2)+1

theorem thinSum (m : ℕ) : L m = ∑ n ∈ active m, small m n := by
  simp only [L,active,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp_all

theorem multinomialBound (i l : ℕ) :
    (i*l).factorial ≤ i.factorial^l * l^(i*l) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.factorial_mul_ascFactorial, Nat.factorial_succ]
    apply (Nat.mul_le_mul ih (Nat.ascFactorial_le_pow_add (i*l) l)).trans
    rw [← Nat.succ_mul, mul_pow (i+1) l, mul_pow (i+1) i.factorial, Nat.succ_mul, pow_add]
    exact le_of_eq (by ring)

private theorem grow (n b : ℕ) :
    n ^ b * n.factorial ≤ (n+b).factorial := by
  have h := Nat.pow_sub_le_descFactorial (n+b) b
  have h' : n^b ≤ (n+b).descFactorial b :=
    (Nat.pow_le_pow_left (by omega : n ≤ n+b+1-b) _).trans h
  have he := Nat.factorial_mul_descFactorial (by omega : b ≤ n+b)
  rw [show n+b-b=n by omega] at he
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ h').trans he.le

theorem activeBound {m n : ℕ} (ha : n ∈ active m) :
    ((n+2)*layer m n).factorial ≤ 2*large m * (layer m n)^((n+2)*layer m n) := by
  have hx := (mem_filter.mp ha).2
  unfold small at hx
  have hh : (n+2).factorial ^ (m/(n+2)) * d (n+2) ≤ large m := by
    by_contra! he
    exact hx (Nat.div_eq_of_lt he)
  apply (multinomialBound (n+2) _).trans
  apply Nat.mul_le_mul_right
  unfold layer
  rw [pow_succ]
  have h1 : (n+2).factorial ≤ 2*d (n+2) := by
    have h2 := factorial_le (by omega : 2 ≤ n+2)
    rw [Nat.factorial_two] at h2
    unfold d
    omega
  exact (Nat.mul_le_mul_left _ h1).trans
    ((le_of_eq (by ring : (n+2).factorial ^ (m/(n+2)) * (2*d (n+2)) =
      2*((n+2).factorial ^ (m/(n+2)) * d (n+2)))).trans (Nat.mul_le_mul_left _ hh))

theorem band {m n J : ℕ} (ha : n ∈ active m)
    (hj : 2 ≤ J) (hm : 4*(J*J) ≤ m) (hm' : J^(4*(J*J)) ≤ m+2)
    (hl : layer m n ≤ J) :
    (n+2)*layer m n < m+2+m/(J*J) := by
  have hn : n < m+1 := mem_range.mp (mem_filter.mp ha).1
  have hu : (n+2)*layer m n ≤ 2*m+2 := by
    unfold layer
    rw [mul_add, mul_one]
    have hh := Nat.mul_div_le m (n+2)
    omega
  have hjm : 4 ≤ J*J := Nat.mul_le_mul hj hj
  have hp : 0 < J*J := by omega
  let b := m/(J*J)
  have hlow : m < (J*J)*b+J*J := by
    unfold b
    rw [mul_comm (J*J) (m/(J*J))]
    exact Nat.lt_div_mul_add hp
  have he : 2*layer m n^((n+2)*layer m n) < (m+2)^b := by
    calc
      _ ≤ J * J^((n+2)*layer m n) := Nat.mul_le_mul hj (Nat.pow_le_pow_left hl _)
      _ = J^((n+2)*layer m n+1) := (pow_succ' _ _).symm
      _ < J^(4*(J*J)*b) := by
        apply Nat.pow_lt_pow_right (by omega)
        rw [mul_assoc 4]
        omega
      _ = (J^(4*(J*J)))^b := pow_mul _ _ _
      _ ≤ (m+2)^b := Nat.pow_le_pow_left hm' _
  by_contra! h
  have he' := Nat.mul_lt_mul_of_pos_right he (Nat.factorial_pos (m+2))
  have hu' := (grow (m+2) b).trans ((factorial_le h).trans (activeBound ha))
  unfold large at hu'
  rw [mul_right_comm 2] at hu'
  exact he'.not_ge hu'

def address (m n : ℕ) := (layer m n, (n+2)*layer m n-m)

theorem address_injective (m : ℕ) : Function.Injective (address m) := by
  intro n n' he
  have h1 : m < (n+2)*layer m n := Nat.lt_mul_div_succ _ (by omega)
  have h2 : m < (n'+2)*layer m n' := Nat.lt_mul_div_succ _ (by omega)
  obtain ⟨he1,he2⟩ := Prod.mk.inj he
  rw [he1] at h1 he2
  have h3 : (n+2)*layer m n' = (n'+2)*layer m n' := by omega
  have h4 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _ : 0 < layer m n') h3
  omega

theorem countBound {m J : ℕ} (hj : 2 ≤ J) (hm : 4*(J*J) ≤ m)
    (hm' : J^(4*(J*J)) ≤ m+2) :
    (active m).card ≤ J*(m/(J*J)+1) + m/J := by
  let p := fun n => layer m n ≤ J
  have h1 : ((active m).filter p).card ≤ J*(m/(J*J)+1) := by
    have hh : ((active m).filter p).card ≤
        ((Icc 1 J) ×ˢ Icc 1 (m/(J*J)+1)).card := by
      apply Finset.card_le_card_of_injOn (address m) _ (address_injective m).injOn
      intro n hn
      obtain ⟨ha,hl⟩ := mem_filter.mp hn
      have hb := band ha hj hm hm' hl
      have hg : m < (n+2)*layer m n := Nat.lt_mul_div_succ _ (by omega)
      simp only [Finset.mem_coe, address,mem_product,mem_Icc]
      exact ⟨⟨Nat.succ_pos _,hl⟩,⟨by omega,by omega⟩⟩
    simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel] using hh
  have h2 : ((active m).filter fun n => ¬ p n).card ≤ m/J := by
    rw [← card_range (m/J)]
    apply Finset.card_le_card
    intro n hn
    have hl := (mem_filter.mp hn).2
    unfold p layer at hl
    have h3 : J*(n+2) ≤ m :=
      (Nat.le_div_iff_mul_le (by omega : 0 < n+2)).mp (by omega)
    rw [mul_comm] at h3
    have h4 := (Nat.le_div_iff_mul_le (by omega : 0 < J)).mpr h3
    exact mem_range.mpr (by omega)
  rw [← Finset.card_filter_add_card_filter_not (s:=active m) p]
  exact Nat.add_le_add h1 h2

/-- 任意固定 c，最终非零项数乘 c 也不超过 m。 -/
theorem zeroDensity (c : ℕ) : ∀ᶠ m : ℕ in atTop, c*(active m).card ≤ m := by
  let J := 4*c+2
  have hj : 2 ≤ J := by unfold J; omega
  filter_upwards [eventually_ge_atTop (4*(J*J)),eventually_ge_atTop (J^(4*(J*J)))] with m hm hm'
  have hb := countBound hj hm (hm'.trans (by omega))
  have h1 := Nat.mul_le_mul_left J hb
  have hh : J*(J*(m/(J*J)+1)+m/J) ≤ 3*m := by
    rw [Nat.mul_add, ← mul_assoc, Nat.mul_add, mul_one]
    have h2 := Nat.mul_div_le m J
    have h3 := Nat.mul_div_le m (J*J)
    omega
  have hc : 4*c ≤ J := by unfold J; omega
  have hu := (Nat.mul_le_mul_right (active m).card hc).trans (h1.trans hh)
  rw [mul_assoc] at hu
  omega

#print axioms thinSum
#print axioms band
#print axioms countBound
#print axioms zeroDensity
end E68.Sparse
