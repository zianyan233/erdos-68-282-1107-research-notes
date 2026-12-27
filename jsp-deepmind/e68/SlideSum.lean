import SlideEGF
import FrameTail
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1400000

variable {K k l : ℕ} {a : Key K}

theorem atom_first (h : l < k) : atom k l 0 = (0:ℚ)^l := by
  by_cases hl : l = 0
  · simp [hl,atom]
  exact (mul_eq_zero.mp (atom_base h)).resolve_left
    (by exact_mod_cast hl) |>.trans (zero_pow hl).symm

def track (k l m : ℕ) := k*(m+1) - (l+1)

theorem track_eq (h : l < k) (m : ℕ) : track k l m+1+l=k*(m+1) := by
  have ht : k ≤ k*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold track;omega

theorem track_inj (h : l < k) : Function.Injective (track k l) := by
  intro i j he
  have ht := track_eq h i
  rw [he,track_eq h j] at ht
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0<k) ht
  omega

theorem atom_series (h : l < k) : HasSum (fun j => (atom k l j:ℝ)) (Frame.I k l) := by
  rw [←hasSum_nat_add_iff' 1,sum_range_one,atom_first h]
  have ht : Frame.I k l - (↑((0:ℚ)^l):ℝ) = Frame.T k 0 0 l := by
    rw [Frame.tail_I (by omega)];simp
  rw [ht]
  apply (track_inj h).hasSum_iff _ |>.mp
  · apply (Frame.term_sum (by omega : 1 ≤ k) 0 0 l).hasSum.congr_fun
    intro j
    rw [Function.comp_apply,atom_plain (by omega) (track_eq h j)]
    simp [Frame.term,Frame.atom,Frame.W]
  · intro j hj
    have hd : ¬ k ∣ j+1+l := by
      rintro ⟨m,hm⟩
      apply hj
      cases m with
      | zero => simp at hm
      | succ m => exact ⟨m,by have := track_eq h m;omega⟩
    simp [atom,hd]

theorem deleted (h : l < k) (N : ℕ) :
    ∃ z : ℤ, (N.factorial:ℝ)*(∑ t ∈ range (N+1), (atom k l t:ℝ)) = z := by
  have ht (t : ℕ) (ht : t ≤ N) :
      ∃ z : ℤ, (N.factorial:ℝ)*(atom k l t:ℝ) = z := by
    obtain ⟨g,_,hg⟩ := atom_int h t
    obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial ht
    have hh : (t.factorial:ℝ)*(atom k l t:ℝ) = g := by exact_mod_cast hg
    refine ⟨(r:ℤ)*g,?_⟩
    rw [hr,Nat.cast_mul,mul_comm (t.factorial:ℝ),mul_assoc,hh]
    simp
  choose! f hf using ht
  refine ⟨∑ t ∈ range (N+1), f t,?_⟩
  rw [Int.cast_sum,mul_sum]
  exact sum_congr rfl (fun i hi => hf i (Nat.le_of_lt_succ (mem_range.mp hi)))

#print axioms atom_series
#print axioms deleted
end
end E68.Slide
