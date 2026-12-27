import Quad41

/-! 小于 3^r 的原义表示，模 2^r 的剩余必须由 1 给出。 -/
namespace Erdos1107.Quadrature
open Nat

lemma low_residue {L : List ℕ} {r : ℕ} (hs : L.sum < 3^r)
    (hf : ∀ x ∈ L, Full r x) : L.sum % 2^r ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons] at hs
    have hl := ih (by omega) (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons,List.length_cons]
    have h : a = 1 ∨ 2^r ∣ a := by
      by_cases ha : a = 1
      · exact Or.inl ha
      by_cases hz : a = 0
      · exact Or.inr (hz ▸ dvd_zero _)
      obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha
      have hd := (hf a (by simp)) p (mem_primeFactors.mpr ⟨hp,hpa,hz⟩)
      have hp2 := hp.two_le
      have he : p = 2 := by
        by_contra hn
        have h1 : 3^r ≤ p^r := Nat.pow_le_pow_left (by omega) _
        have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
        omega
      exact Or.inr (he ▸ hd)
    rcases h with he|hd
    · rw [he,Nat.add_mod]
      have h1 := Nat.mod_le 1 (2^r)
      exact le_trans (Nat.mod_le _ _) (by omega)
    · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
      omega

theorem small_gap {r m : ℕ} (hm : m < 3^r) (h : r+1 < m % 2^r) :
    ¬ SumOfRPowerful r m := by
  rintro ⟨L,hl,hf,rfl⟩
  exact (not_le_of_gt h) (le_trans (low_residue hm hf) hl)

theorem genuine :
    ¬ SumOfRPowerful 4 41 ∧ ∀ᶠ H in Filter.atTop, SumOfRPowerful 4 (41*H^5) :=
  ⟨small_gap (by decide) (by decide), Example.all_large⟩

#print axioms low_residue
#print axioms small_gap
#print axioms genuine
end Erdos1107.Quadrature
