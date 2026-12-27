import GroupVal
namespace E68.Grouped
open Finset
noncomputable section
set_option maxHeartbeats 1400000

variable {p i j M : ℕ}

theorem distant (hp : p.Prime) (hi : p ≤ i) (hj : p ≤ j)
    (hd : 2*(i.factorial^2+1) ≤ j) :
    level (heightP p) i < level (heightP p) j := by
  let t := i.factorial^2+1
  have hl : 2*t ≤ j := hd
  have hj0 := hp.pos.trans_le hj
  have hval : heightP p j ≤ j :=
    (Nat.factorization_factorial_le_div_pred hp _).trans (Nat.div_le_self _ _)
  have h1 : i.factorial^(heightP p j) < j.factorial := by
    calc
      _ ≤ i.factorial^(2*(j-t)) := Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
      _ < t^(j-t) := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans
        (Nat.factorial_mul_pow_sub_le_factorial (by omega))
  have h2 : (heightP p j : ℝ) * Real.log (i.factorial:ℝ) < Real.log (j.factorial:ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast h1)
  have h3 : 1 ≤ (heightP p i:ℝ) := by exact_mod_cast (height_pos hp hi)
  have hpj : 0 < (heightP p j:ℝ) := by exact_mod_cast (height_pos hp hj)
  unfold level
  apply lt_of_le_of_lt (div_le_self (Real.log_nonneg
    (show (1:ℝ) ≤ i.factorial by exact_mod_cast Nat.factorial_pos _)) h3)
  exact (lt_div_iff₀ hpj).mpr (by rwa [mul_comm])

theorem initial_around (hp : p.Prime) (hi : p ≤ i) :
    ∃ I : Finset ℕ, Initial p I ∧ i ∈ I := by
  let N := i + 2*(i.factorial^2+1)
  let I := (Icc p N).filter fun m => level (heightP p) m ≤ level (heightP p) i
  refine ⟨I,⟨fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1,?_⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,Nat.le_add_right _ _⟩,le_rfl⟩⟩
  intro m hm k hk hn
  apply lt_of_le_of_lt (mem_filter.mp hm).2
  rcases le_or_gt k N with h|h
  · exact not_le.mp fun h1 => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,h⟩, h1⟩)
  exact distant hp hi hk ((Nat.le_add_left _ _).trans h.le)

theorem abundant (hp : p.Prime) (M : ℕ) :
    ∃ I : Finset ℕ, Initial p I ∧ I.Nonempty ∧ M.factorization p < ∑ j ∈ I, heightP p j := by
  let n := M.factorization p + 1
  have h := Nat.le_mul_of_pos_right p (show 0 < n by unfold n; omega)
  obtain ⟨I,ht,hi⟩ := initial_around hp h
  refine ⟨I,ht,⟨_,hi⟩, lt_of_lt_of_le ?_ (single_le_sum
    (f:=heightP p) (fun _ _ => Nat.zero_le _) hi)⟩
  rw [heightP,Nat.factorization_factorial_mul hp]
  unfold n
  omega

theorem exists_live {v : Finset ℕ} {a : ℕ → ℤ} (h : Mass v a M) :
    ∃ x, live v a x := by
  obtain ⟨I,ht,⟨i,hi⟩,hb⟩ := abundant Nat.prime_two M
  obtain ⟨x,hx,_⟩ := full Nat.prime_two h ht hi hb
  exact ⟨x,hx⟩

#print axioms initial_around
#print axioms abundant
#print axioms exists_live
end
end E68.Grouped
