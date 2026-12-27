import RippleLaw

namespace E68.Ripple
open E68.Orbit E68.Quad E68.Differences E68.Stair
noncomputable section
set_option maxHeartbeats 1250000

variable {n K R : ℕ}

theorem endpoint (hn : 100 ≤ n) (x : ℕ) (hx : 0 < x) :
    ∃ z : ℕ, 0 < (x:ℝ)*freq n 0 - z - ((B (by omega : 2 ≤ n) x).val:ℝ) ∧
      (x:ℝ)*freq n 0 - z - ((B (by omega : 2 ≤ n) x).val:ℝ) < 6/(n:ℝ) := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨t,ht⟩ := stop h2 x
  have hB := value h2 ht
  have hu := ht.2
  rw [walk_nat] at hB hu
  have hl : go n x t < d (n+t) := by exact_mod_cast hu
  obtain ⟨z,h1,h3⟩ := tail hn hx hl
  have h4 : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h5 : 4/((n:ℝ)-1) ≤ 5/(n:ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)];linarith
  have h6 : 0 < (d (n+t):ℝ) := dr (by omega)
  have h7 : 0 < ((n+t).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h8 : (d (n+t):ℝ)+1 = (n+t).factorial := by
    exact_mod_cast (show d (n+t)+1=(n+t).factorial from Nat.sub_add_cancel (Nat.factorial_pos _))
  have h9 : (n:ℝ) ≤ (n+t).factorial := by
    have hh : (n:ℝ) ≤ ↑(n+t:ℕ) := by exact_mod_cast Nat.le_add_right n t
    linarith [dscale (by omega : 100 ≤ n+t)]
  have h10 : 0 < (n:ℝ) := by linarith
  have h11 : (go n x t:ℝ)/d (n+t) - (go n x t:ℝ)/(n+t).factorial =
      ((go n x t:ℝ)/d (n+t))*(1/(n+t).factorial:ℝ) := by
    field_simp
    linear_combination -(go n x t:ℝ)*h8
  have h12 : (go n x t:ℝ)/d (n+t) ≤ 1 := by
    rw [div_le_iff₀ h6,one_mul];exact_mod_cast hl.le
  have h13 := (mul_le_of_le_one_left (one_div_pos.mpr h7).le h12).trans
    (one_div_le_one_div_of_le h10 h9)
  have h14 := mul_nonneg (div_nonneg (Nat.cast_nonneg (α:=ℝ) (go n x t)) h6.le)
    (one_div_pos.mpr h7).le
  rw [← h11] at h13 h14
  refine ⟨z,?_⟩
  rw [hB, freq, Nat.add_zero,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have h15 := h3.trans_le h5
  constructor
  · linarith only [h1,h14]
  · rw [show (6:ℝ)/n=5/n+1/n by ring]
    linarith only [h15,h13]

theorem reached [NeZero R] (hn : 100 ≤ n) (hR : n ≤ R) (x : ℕ) (hx : 0 < x)
    (v : Tape K R) :
    ∃ y : ℕ, x ≤ y ∧
      Near ((B (by omega : 2 ≤ n) y).val:ℝ) (cell (v 0)) (8/(n:ℝ)) ∧
      ∀ i : Fin K, Near (phase n y i.val) (cell (v i.succ)) (11/(n:ℝ)) := by
  obtain ⟨u,rfl⟩ := (wave_bijective n x).2 v
  have hs : x ≤ shove n x u := Nat.le_add_right _ _
  refine ⟨shove n x u,hs,?_,close hn hR x u⟩
  obtain ⟨z,h1,h2⟩ := endpoint hn _ (hx.trans_le hs)
  have he : Near ((B (by omega : 2 ≤ n) (shove n x u)).val:ℝ)
      (shove n x u * freq n 0) (6/(n:ℝ)) := by
    refine ⟨-(z:ℤ),?_⟩
    rw [Int.cast_neg,Int.cast_natCast,abs_le]
    constructor <;> linarith only [h1,h2]
  rw [show wave n x u 0 = tune n x u 0 by simp [wave,flip]]
  apply (he.trans (tuned hn hR x u 0)).weaken
  exact le_of_eq (by ring)

#print axioms endpoint
#print axioms reached
end
end E68.Ripple
