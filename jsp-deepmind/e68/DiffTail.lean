import DiffCM

namespace E68.Differences
open Nat
noncomputable section

def layer (k m : ℕ) : ℝ := ∑' t : ℕ, 1 / (((m+(t+1)).factorial:ℝ)^k)
def r (k i : ℕ) : ℝ := ∑' t, piece k t i

theorem geom {k : ℕ} (hk : 1 ≤ k) (t i : ℕ) :
    piece k t i ≤ (1 / ((i:ℝ)+1))^k * (1/2:ℝ)^t := by
  induction t with
  | zero => rw [piece_zero]; simp
  | succ t ih =>
    rw [piece_succ, pow_succ (1/2:ℝ) t, ← mul_assoc]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    have hu : 1 / ((↑(i+(t+1):ℕ):ℝ)+1) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) t]
    exact le_trans (pow_le_pow_left₀ (by positivity) hu k)
      ((pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (pow_one _))

theorem sum_piece {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    Summable (fun t => piece k t i) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (h.mul_left ((1/((i:ℝ)+1))^k)).of_nonneg_of_le
    (fun t => (piece_posdif hk t 0 i).le) (fun t => geom hk t i)

theorem sum_layer {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    Summable (fun t : ℕ => 1 / (((i+(t+1)).factorial:ℝ)^k)) := by
  have h := (sum_piece hk i).mul_left (1/((i.factorial:ℝ)^k))
  apply h.congr
  intro t
  unfold piece
  rw [div_pow]
  field_simp

theorem r_eq {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    r k i = (i.factorial:ℝ)^k * layer k i := by
  have h := (sum_layer hk i).hasSum.mul_left ((i.factorial:ℝ)^k)
  unfold r layer
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro t
  simp [piece, div_eq_mul_inv, mul_pow, inv_pow]

theorem r_bound {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    r k i ≤ 2 * (1 / ((i:ℝ)+1))^k := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs := (h.hasSum.mul_left ((1 / ((i:ℝ)+1))^k))
  apply le_trans ((sum_piece hk i).tsum_le_tsum (fun t => geom hk t i) hs.summable)
  rw [hs.tsum_eq, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num
  exact le_of_eq (mul_comm _ _)

theorem sum_diff {k : ℕ} (hk : 1 ≤ k) (h i : ℕ) :
    HasSum (fun t => Δ h (piece k t) i) (Δ h (r k) i) := by
  induction h generalizing i with
  | zero => exact (sum_piece hk i).hasSum
  | succ h ih => exact (ih i).sub (ih (i+1))

theorem r_posdif {k : ℕ} (hk : 1 ≤ k) : PosDif (r k) := by
  intro h i
  have hs := sum_diff hk h i
  rw [← hs.tsum_eq]
  exact hs.summable.tsum_pos (fun t => (piece_posdif hk t h i).le) 0 (piece_posdif hk 0 h i)

/-- G1 的离散证明。 -/
theorem diff_bound {k : ℕ} (hk : 1 ≤ k) (h a i : ℕ) :
    0 < Δ h (r k) (i+a) ∧
    (Nat.choose (a+h) h:ℝ) * Δ h (r k) (i+a) ≤ 2 * (1 / ((i:ℝ)+1))^k :=
  ⟨r_posdif hk _ _, (binomBound (r_posdif hk) a h i).trans (r_bound hk i)⟩

theorem central {k : ℕ} (hk : 1 ≤ k) {h : ℕ} (hh : 4 ≤ h) (i : ℕ) :
    4^h * Δ h (r k) (i+h) ≤ 2 * h * (1 / ((i:ℝ)+1))^k := by
  obtain ⟨hpos,hb⟩ := diff_bound hk h h i
  have hu : (4:ℝ)^h ≤ (h:ℝ) * Nat.choose (h+h) h := by
    have hu' := (Nat.four_pow_lt_mul_centralBinom h hh).le
    unfold Nat.centralBinom at hu'
    rw [two_mul] at hu'
    exact_mod_cast hu'
  apply le_trans (mul_le_mul_of_nonneg_right hu hpos.le)
  rw [mul_assoc, mul_comm (2:ℝ) (h:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end
#print axioms r_eq
#print axioms r_posdif
#print axioms diff_bound
#print axioms central
end E68.Differences
