import Kernel
import Mathlib.Data.Nat.Prime.Int

/-! AT 换格的有限内核：固定有理图至多容有界个新分母。 -/
namespace Erdos1107.Slab
open Finset

lemma prime_power_cancel {p : ℕ} (hp : p.Prime) {b x : ℤ} (hb : ¬(p : ℤ) ∣ b)
    (r : ℕ) (h : (p : ℤ)^r ∣ b*x) : (p : ℤ)^r ∣ x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have ppos : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp' := Nat.prime_iff_prime_int.mp hp
    rw [pow_succ'] at h ⊢
    have hx := (hp'.dvd_mul.mp (dvd_trans (dvd_mul_right _ _) h)).resolve_left hb
    obtain ⟨y,rfl⟩ := hx
    rw [mul_left_comm b] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left ppos).mp h))

theorem graph_divisor {p r : ℕ} (hp : p.Prime) {b c h l a : ℤ}
    (hh : h ≠ 0) (hsmall : h.natAbs < p) (hl : ¬ (p : ℤ)^r ∣ l)
    (heq : (p : ℤ)^r*c = b*(a*p^r-h*l)) :
    (p : ℤ) ∣ b := by
  have hph : ¬ (p : ℤ) ∣ h := by
    intro hd
    exact Nat.not_le_of_gt hsmall
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Int.natCast_dvd.mp hd))
  by_contra hn
  have hx : (p : ℤ)^r ∣ a*p^r-h*l :=
    prime_power_cancel hp hn _ ⟨c,heq.symm⟩
  have hy : (p : ℤ)^r ∣ h*l := by
    have := dvd_sub (dvd_mul_left ((p:ℤ)^r) a) hx
    simpa using this
  exact hl (prime_power_cancel hp hph _ hy)

/-- 任意非零纯子式 b 可以作固定图分母；
    c 对每个素数另取（整线性形式在短向量前 k 个坐标的值）。 -/
theorem one_graph {S : Finset ℕ} {L r : ℕ} {b : ℤ} (hb : b ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ L ≤ p ∧
      ∃ a c h l : ℤ, h ≠ 0 ∧ h.natAbs < p ∧ ¬ (p : ℤ)^r ∣ l ∧
         (p : ℤ)^r*c = b*(a*p^r-h*l)) :
    L ^ S.card ≤ b.natAbs := by
  have hsub : S ⊆ b.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hpr,_,a,c,h,l,hn,hs,hl,eq⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpr, Int.natCast_dvd.mp (graph_divisor hpr hn hs hl eq), Int.natAbs_ne_zero.mpr hb⟩
  have hd : (∏ p ∈ S, p) ∣ b.natAbs :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
  calc
    L ^ S.card = ∏ _p ∈ S, L := by simp
    _ ≤ ∏ p ∈ S, p := prod_le_prod fun p hp => (hS p hp).2.1
    _ ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd

#print axioms prime_power_cancel
#print axioms graph_divisor
#print axioms one_graph
end Erdos1107.Slab
