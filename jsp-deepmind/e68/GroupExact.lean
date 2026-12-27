import GroupMark
namespace E68.Grouped
open Finset Filter
noncomputable section
set_option maxHeartbeats 1400000
variable {M N p i l m : ℕ} {v : Finset ℕ} {x : ℝ} {a : ℕ → ℤ}

theorem item_window (hn : (M:ℝ) < x*N) (hx : 0 < x) (h : Mark p l x)
    (hl : 0 < l) (hm : 0 < m) (hm' : m ≤ M) (hi : item a m i x ≠ 0) :
    i ∈ Icc p N := by
  unfold item at hi
  split at hi
  next h1 =>
    obtain ⟨k,hk,he⟩ := h1
    rw [mem_Icc]
    constructor
    · by_contra! hlt
      have hw := h m i k hm he
      rw [heightP,Nat.factorization_factorial_eq_zero_of_lt hlt,mul_zero] at hw
      omega
    by_contra! hlt
    have ha : (N:ℝ) ≤ (i.factorial:ℝ)^k := by
      exact_mod_cast hlt.le.trans ((Nat.self_le_factorial i).trans (Nat.le_self_pow hk.ne' _))
    have hb := mul_le_mul_of_nonneg_left ha hx.le
    rw [he] at hb
    exact (not_le.mpr hn) (hb.trans (by exact_mod_cast hm'))
  exact False.elim (hi rfl)

theorem row_exact (hn : (M:ℝ) < x*N) (hx : 0 < x) (h : Mark p l x)
    (hl : 0 < l) (hp : 2 ≤ p) (hv : ∀ m ∈ v, 0 < m) (ht : ∀ m ∈ v, m ≤ M)
    {L : ℕ} (hL : N ≤ L) :
    budget v a x L = rowCount (Icc p N) v (heightP p) (countP p) a l x := by
  rw [budget,rowCount]
  have hs : Icc p N ⊆ Icc 2 L := fun i hi => mem_Icc.mpr
    ⟨hp.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hL⟩
  rw [← sum_subset hs (f:=fun i => ∑ m ∈ v, item a m i x) (by
    intro i _ hi
    exact sum_eq_zero fun m hm => by_contra fun he =>
      hi (item_window hn hx h hl (hv m hm) (ht m hm) he))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun m hm => match_item h hl (hv m hm)

theorem height_pos (hp : p.Prime) (hi : p ≤ i) : 0 < heightP p i :=
  hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hi)

def live (v : Finset ℕ) (a : ℕ → ℤ) (x : ℝ) : Prop :=
  0 < x ∧ (∀ n : ℕ, x ≠ n) ∧ ∃ c : ℤ, c ≠ 0 ∧ ∀ᶠ L : ℕ in atTop, budget v a x L = c

theorem lasting (hn : (M:ℝ) < x*N) (hx : 0 < x) (hl : 0 < l) (hp : 2 ≤ p)
    (hv : ∀ m ∈ v, 0 < m) (ht : ∀ m ∈ v, m ≤ M)
    (he : rowCount (Icc p N) v (heightP p) (countP p) a l x ≠ 0) :
    live v a x := by
  have h := mark_ex hv he
  exact ⟨hx,not_nat hx hl h,_,he,(eventually_ge_atTop N).mono fun _ hL =>
    row_exact hn hx h hl hp hv ht hL⟩

#print axioms row_exact
#print axioms lasting
end
end E68.Grouped
