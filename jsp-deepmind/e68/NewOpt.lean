import NewCost
namespace E68.Newton
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 850000

theorem poly_ext {V W : ℤ[X]} (s : ℕ)
    (he : ∀ j ≥ s, V.eval (node j) = W.eval (node j)) : V = W := by
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun t => node (s+t)) := by
    intro t u h
    exact Nat.add_left_cancel (node_mono.injective h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨j,rfl⟩
  exact he _ (by omega)

theorem first {P : ℤ[X]} {D : ℕ} (h0 : P ≠ 0) (hp : P.natDegree ≤ D) :
    ∃ s ≤ D, P.eval (node s) ≠ 0 ∧ ∀ j < s, P.eval (node j) = 0 := by
  classical
  have hx : ∃ j, P.eval (node j) ≠ 0 := by
    by_contra! hn
    exact h0 (poly_ext 0 (by intro j _; simp [hn]))
  let s := Nat.find hx
  have he : ∀ j < s, P.eval (node j) = 0 := by
    intro j hj
    exact not_ne_iff.mp (Nat.find_min hx hj)
  have hs := natDegree_le_of_dvd (basis_dvd he) h0
  rw [basis_deg] at hs
  exact ⟨s,hs.trans hp,Nat.find_spec hx,he⟩

theorem lock {V : ℤ[X]} {s : ℕ} (hu : V.eval (node s) = 1 ∨ V.eval (node s) = -1)
    (j : ℕ) (hj : s ≤ j) : V.eval (node j) ≠ 0 := by
  rcases hj.eq_or_lt with hj | hj
  · subst j; omega
  intro hz
  have hd := sub_dvd_eval_sub (node j) (node s) V
  have hf := far hj
  have hm : node j - node s ∣ 1 := by
    cases hu with
    | inl h => simpa [hz,h] using hd
    | inr h => simpa [hz,h] using hd
  have hunit := Int.isUnit_iff.mp (isUnit_of_dvd_one hm)
  omega

theorem val_low {V : ℤ[X]} {j : ℕ} (hj : V.eval (node j) ≠ 0) :
    1 ≤ |value V j| := by
  have hx : V.eval (node j) ≤ -1 ∨ 1 ≤ V.eval (node j) := by omega
  unfold value
  cases hx with
  | inl h =>
    have : (↑(V.eval (node j):ℤ):ℝ) ≤ -1 := by exact_mod_cast h
    linarith [neg_le_abs (↑(V.eval (node j):ℤ):ℝ)]
  | inr h =>
    have : (1:ℝ) ≤ ↑(V.eval (node j):ℤ) := by exact_mod_cast h
    exact this.trans (le_abs_self _)

theorem large {V : ℤ[X]} {j : ℕ} (hj : V.eval (node j) ≠ 0)
    (hu : ¬(V.eval (node j) = 1 ∨ V.eval (node j) = -1)) :
    2 ≤ |value V j| := by
  have hx : V.eval (node j) ≤ -2 ∨ 2 ≤ V.eval (node j) := by omega
  unfold value
  cases hx with
  | inl h =>
    have : (↑(V.eval (node j):ℤ):ℝ) ≤ -2 := by exact_mod_cast h
    linarith [neg_le_abs (↑(V.eval (node j):ℤ):ℝ)]
  | inr h =>
    have : (2:ℝ) ≤ ↑(V.eval (node j):ℤ) := by exact_mod_cast h
    exact this.trans (le_abs_self _)

theorem rigid {V : ℤ[X]} {s : ℕ}
    (hx : ∀ j ≥ s, |value V j| = 1) : V=1 ∨ V= -1 := by
  apply sq_eq_one_iff.mp
  apply poly_ext s
  intro j hj
  rw [eval_pow, eval_one]
  have he := hx j hj
  have ht : (↑(V.eval (node j):ℤ):ℝ)^2 = 1 := by
    rw [← sq_abs]
    unfold value at he
    rw [he,one_pow]
  exact_mod_cast ht

theorem optimal {D s : ℕ} (hs : s ≤ D) (P : ℤ[X]) (hp : P.natDegree ≤ D)
    (hv : P.eval (node s) ≠ 0) (hz : ∀ j < s, P.eval (node j) = 0) :
    0 < cost D (basis s) ∧
      (P = basis s ∨ P = -basis s ∨ cost D (basis s) < cost D P) := by
  obtain ⟨hpos,hb⟩ := cost_basis hs
  refine ⟨hpos,?_⟩
  obtain ⟨V,rfl⟩ := basis_dvd hz
  have hn : V.eval (node s) ≠ 0 := by
    rw [eval_mul] at hv
    exact right_ne_zero_of_mul hv
  by_cases h1 : V.eval (node s) = 1 ∨ V.eval (node s) = -1
  · by_cases he : ∀ j ≥ s, |value V j| = 1
    · rcases rigid he with h|h
      · left; simp [h]
      · right; left; simp [h]
    push Not at he
    obtain ⟨j,hj,he⟩ := he
    right; right
    unfold cost
    refine (w_sum (P:=basis s) (D:=D) (by rw [basis_deg]; exact hs)).tsum_lt_tsum
      (i:=j) ?_ ?_ (w_sum hp)
    · intro t
      rw [w_mul]
      by_cases ht : t < s
      · rw [w_prev ht,zero_mul]
      exact le_mul_of_one_le_right (w_pos _ _ _) (val_low (lock h1 t (by omega)))
    · rw [w_mul]
      exact lt_mul_of_one_lt_right (w_main hs hj).1
        (lt_of_le_of_ne (val_low (lock h1 j hj)) (Ne.symm he))
  · right; right
    have hl := large hn h1
    refine hb.trans_le (le_trans ?_ ((w_sum hp).le_tsum s (fun j _ => w_pos _ _ j)))
    rw [w_mul, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hl (w_pos _ _ _)

end
#print axioms first
#print axioms lock
#print axioms optimal
end E68.Newton
