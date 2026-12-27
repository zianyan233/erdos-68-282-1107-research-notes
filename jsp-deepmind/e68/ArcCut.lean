import ArcScale
import SparseError
namespace E68.Arc
open E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1500000

def dropOne (n i : ℕ) : ℚ :=
  1 / ((d i:ℚ)*(i.factorial:ℚ)^Nat.log i.factorial n.factorial)

def band (m n : ℕ) := (range (n+1)).filter fun i => m < i

def cut (m n : ℕ) := H n - ∑ i ∈ band m n, dropOne n i

theorem dropBound {n i : ℕ} (hi : 2 ≤ i) :
    0 < (n.factorial:ℝ) * (dropOne n i:ℝ) ∧
    (n.factorial:ℝ) * (dropOne n i:ℝ) ≤ 2 := by
  have hd := dpos hi
  have hp : 1 < i.factorial := lt_of_lt_of_le hi (Nat.self_le_factorial i)
  have hs := Nat.lt_pow_succ_log_self hp n.factorial
  rw [pow_succ'] at hs
  have h2 : i.factorial ≤ 2*d i := by unfold d;omega
  have hr := hs.le.trans (Nat.mul_le_mul_right _ h2)
  rw [dropOne,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_natCast,mul_one_div]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),←mul_assoc]
  exact_mod_cast hr

theorem trueBound {n : ℕ} (hn : 3 ≤ n) :
    0 < (n.factorial:ℝ)*(S-(H n:ℝ)) ∧ (n.factorial:ℝ)*(S-(H n:ℝ)) < 1 := by
  let j := n-2
  have hj : 1 ≤ j := by unfold j;omega
  have hN : n = j+2 := by unfold j;omega
  have he : S - (H n:ℝ) = ∑' t, Sparse.a (t+(j+1)) := by
    rw [H,Transfer.prefix_sum,show n-1 = j+1 by omega,
      show S = (∑ i ∈ range (j+1), Sparse.a i) + ∑' i, Sparse.a (i+(j+1)) from
      ((show Summable Sparse.a from originalSummable).sum_add_tsum_nat_add _).symm]
    simp only [Sparse.a,add_sub_cancel_left]
  rw [he]
  refine ⟨?_,by simpa only [Sparse.large,←hN] using (Sparse.tailErr j hj).2⟩
  apply mul_pos (by positivity)
  have ht := (summable_nat_add_iff (j+1)).mpr (show Summable Sparse.a from originalSummable)
  apply ht.tsum_pos (fun t => by rw [Sparse.aeq]; positivity) 0
  rw [Sparse.aeq]
  have hd := dpos (by omega : 2 ≤ 0+(j+1)+2)
  positivity

#print axioms dropBound
#print axioms trueBound
end
end E68.Arc
