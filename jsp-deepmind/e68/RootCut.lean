import LaneOriginal
namespace E68.Lane
open Finset E68.Vert
noncomputable section
set_option maxHeartbeats 1450000
variable {ι : Type} [Fintype ι] [LinearOrder ι] {H : ι → ℕ}
    {A : Deck ι} {a : ι → ℤ} {z : Row} {F Z : Ser} {D E : ℝ} {i : ι}

def noise (H : ι → ℕ) (F Z : Ser) (D E : ℝ) (A : Deck ι) (i : ι) (n : ℕ) :=
  E * expense Z n + below H (matrix F Z D A) i n

theorem past (hu : Undo F Z) (ha : Small H a) (hi : ∀ j, a j ≠ 0 → j ≤ i)
    (he : ∀ n, |PowerSeries.coeff n (signal F D A z a)| ≤ E) (n : ℕ) :
    |(z n:ℝ)+a i * matrix F Z D A n i| ≤ noise H F Z D E A i n := by
  let K := matrix F Z D A
  let t := ∑ j, a j * K n j
  have hb : |(z n:ℝ) + t| ≤ E * expense Z n := by
    unfold t K
    rw [←decode hu]
    rw [section_at hu.low',expense,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (he k) (abs_nonneg _)
  have hh : |t - a i*K n i| ≤ below H K i n := cut ha hi _ _
  have hw := abs_add_le ((z n:ℝ) + t) (-(t-a i*K n i))
  rw [abs_neg,←sub_eq_add_neg,add_comm (z n:ℝ) t,add_sub_sub_cancel] at hw
  rw [add_comm] at hb
  exact hw.trans (add_le_add hb hh)

theorem clear {N b : ℕ} (hz : ∀ n > b, z n = 0)
    (hu : Undo F Z) (ha : Small H a) (hi : ∀ j, a j ≠ 0 → j ≤ i)
    (hi' : a i ≠ 0) (he : ∀ n, |PowerSeries.coeff n (signal F D A z a)| ≤ E)
    (ht : noise H F Z D E A i N < |matrix F Z D A N i|)
    (hw : ∀ n > N, n ≤ b → noise H F Z D E A i n +
      H i * |matrix F Z D A n i| < 1) :
    z N ≠ 0 ∧ ∀ n > N, z n = 0 := by
  constructor
  · intro h
    have hc := past hu ha hi he N
    rw [h,Int.cast_zero,zero_add,abs_mul] at hc
    exact not_lt_of_ge ((le_mul_of_one_le_left (abs_nonneg _)
      (show (1:ℝ) ≤ |(a i:ℝ)| by exact_mod_cast Int.one_le_abs hi')).trans hc) ht
  intro n hn
  by_cases h : n ≤ b
  · apply force
    let t := (a i:ℝ)*matrix F Z D A n i
    have hk := abs_sub_le ((z n:ℝ)+t) 0 t
    rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at hk
    apply lt_of_le_of_lt hk
    apply lt_of_le_of_lt _ (hw n hn h)
    apply add_le_add (past hu ha hi he n)
    unfold t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.2 i) (abs_nonneg _)
  exact hz _ (lt_of_not_ge h)

#print axioms past
#print axioms clear
end
end E68.Lane
