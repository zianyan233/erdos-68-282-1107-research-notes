import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! AQ：有限坏部压缩。逐次除去一个一次式，不需要在剩余环作插值除法。 -/
namespace Erdos1107.FullSlices
open Polynomial Finset

theorem cancel_prime {p x y : ℤ} (hp : Prime p) {b a : ℕ}
    (hn : ¬p^(b+1) ∣ x) (hd : p^(a+b+1) ∣ x*y) : p^(a+1) ∣ y := by
  induction a generalizing y with
  | zero =>
    rw [zero_add] at hd
    simpa using (prime_pow_succ_dvd_mul hp hd).resolve_left hn
  | succ a ih =>
    have hd' : p^(b+1) ∣ x*y := dvd_trans (pow_dvd_pow p (by omega)) hd
    obtain ⟨z,rfl⟩ := (prime_pow_succ_dvd_mul hp hd').resolve_left hn
    have h : p^(a+b+1) ∣ x*z := by
      rw [show a+1+b+1=(a+b+1)+1 by omega, pow_succ', mul_left_comm] at hd
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

theorem coset_bound {p : ℤ} (hp : Prime p) (b d : ℕ)
    (F : ℤ[X]) (hF : ¬C p ∣ F) (he : F.natDegree ≤ d) (s : Finset ℤ)
    (hs : ∀ x ∈ s, p^(d*b+1) ∣ F.eval x)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x≠y → ¬p^(b+1) ∣ y-x) : s.card ≤ d := by
  induction d generalizing F s with
  | zero =>
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)
    have h0 := hs x hx
    rw [eq, eval_C,zero_mul,zero_add,pow_one] at h0
    exact hF (eq.symm ▸ map_dvd C h0)
  | succ d ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x,hx⟩ := h
      let G := F /ₘ (X-C x)
      have hG : G.natDegree ≤ d := by
        unfold G
        rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
        omega
      have eq : C (F.eval x)+(X-C x)*G=F := by
        rw [← modByMonic_X_sub_C_eq_C_eval]
        exact modByMonic_add_div _ _
      have hn : ¬ C p ∣ G := by
        intro hv
        have hx' : p ∣ F.eval x := dvd_trans (dvd_pow_self _ (by omega)) (hs x hx)
        exact hF (eq ▸ dvd_add (map_dvd C hx') (dvd_mul_of_dvd_right hv _))
      have hh : ∀ y ∈ s.erase x, p^(d*b+1) ∣ G.eval y := by
        intro y hy
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        have e := congrArg (eval y) eq
        simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at e
        have hxy := hs y hy
        rw [←e] at hxy
        have ht := (dvd_add_right (hs x hx)).mp hxy
        rw [Nat.succ_mul] at ht
        exact cancel_prime hp (sep _ hx _ hy ne.symm) ht
      have bound := ih G hn hG (s.erase x) hh
        (fun u hu v hv => sep _ (mem_of_mem_erase hu) _ (mem_of_mem_erase hv))
      rw [card_erase_of_mem hx] at bound
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms cancel_prime
#print axioms coset_bound
end Erdos1107.FullSlices
