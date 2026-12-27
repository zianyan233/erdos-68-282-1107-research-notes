import FrameScale

namespace E68.Frame
open Finset E68.Telescope
noncomputable section
set_option maxHeartbeats 1350000

def term (k r s l j : ℕ) := atom k r s l (j+(r+1))
def T (k r s l : ℕ) := ∑' j, term k r s l j
def I (k l : ℕ) := ∑' m : ℕ, (m:ℝ)^l / (m.factorial:ℝ)^k

theorem edge_bound {k r s l t : ℕ}
    (hb : ∀ j, column k r s l j ≤ edge k r t * (1/(j.factorial:ℝ))) :
    Summable (term k r s l) ∧ 0 < T k r s l ∧ T k r s l < 3 * edge k r t := by
  have hm := E_sum.mul_left (edge k r t)
  have hs := hm.summable.of_nonneg_of_le (fun j => (column_pos k r s l j).le) hb
  have hx : HasSum (term k r s l) (∑' j, column k r s l j) := by
    rw [←hasSum_nat_add_iff' s]
    have hz : ∑ j ∈ range s, term k r s l j = 0 := by
      refine sum_eq_zero ?_
      intro j hj
      simp only [term,atom,show j+(r+1)=r+1+j by omega,high_zero (mem_range.mp hj),Int.cast_zero,
        mul_zero,zero_div]
    rw [hz,sub_zero]
    apply hs.hasSum.congr_fun
    intro j
    rw [term,column,show j+s+(r+1)=r+1+(s+j) by omega]
  refine ⟨hx.summable,?_⟩
  rw [T,hx.tsum_eq]
  refine ⟨hs.tsum_pos (fun j => (column_pos k r s l j).le) 0 (column_pos _ _ _ _ _),?_⟩
  apply lt_of_le_of_lt (hs.tsum_le_tsum hb hm.summable)
  rw [hm.tsum_eq,mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith [E_bounds.2]) (by unfold edge;positivity)

theorem edge0 {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) :
    0 < T k r t 0 ∧ T k r t 0 < 3*edge k r t :=
  (edge_bound (col_hi hk r t)).2

theorem edge1 {k l : ℕ} (hl : l < k) (r t : ℕ) :
    0 < T k r (t+1) l ∧ T k r (t+1) l < 3*edge k r t :=
  (edge_bound (col_pow hl r t)).2

theorem term_inc (k r s l j : ℕ) :
    term k r s (l+1) j =
      term k r (s+1) l j + ((r:ℝ)+s+1)*term k r s l j := by
  unfold term atom
  rw [wstep,pow_succ]
  push_cast;ring

theorem term_sum {k : ℕ} (hk : 1 ≤ k) (r s l : ℕ) :
    Summable (term k r s l) := by
  induction l generalizing s with
  | zero => exact (edge_bound (col_hi hk r s)).1
  | succ l ih =>
    apply ((ih (s+1)).add ((ih s).mul_left ((r:ℝ)+s+1))).congr
    intro j;exact (term_inc _ _ _ _ _).symm

theorem T_inc {k : ℕ} (hk : 1 ≤ k) (r s l : ℕ) :
    T k r (s+1) l = T k r s (l+1) - ((r:ℝ)+s+1)*T k r s l := by
  have hs := (term_sum hk r (s+1) l).hasSum.add
    ((term_sum hk r s l).hasSum.mul_left ((r:ℝ)+s+1))
  rw [eq_sub_iff_add_eq]
  exact (hs.congr_fun (term_inc k r s l)).tsum_eq.symm

theorem tail_I {k : ℕ} (hk : 1 ≤ k) (r l : ℕ) :
    T k r 0 l = I k l - ∑ m ∈ range (r+1), (m:ℝ)^l / (m.factorial:ℝ)^k := by
  have hs : HasSum (fun m : ℕ => (m:ℝ)^l / (m.factorial:ℝ)^k)
      (T k r 0 l + ∑ m ∈ range (r+1), (m:ℝ)^l / (m.factorial:ℝ)^k) := by
    rw [← hasSum_nat_add_iff' (r+1),add_sub_cancel_right]
    apply (term_sum hk r 0 l).hasSum.congr_fun
    intro j;simp [term,atom,W]
  rw [I,hs.tsum_eq,add_sub_cancel_right]

#print axioms edge0
#print axioms edge1
#print axioms T_inc
#print axioms tail_I
end
end E68.Frame
