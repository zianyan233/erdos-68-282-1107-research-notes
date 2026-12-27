import MirrorBase

namespace E68.Mirror
open E68.Differences E68.Transfer E68.Stair E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1300000

def mass (i : ℕ) : ℝ := (i.factorial:ℝ)*δ i
def jump (s : ℝ) (t : ℕ) : ℝ := s*mass (t+2)+col X t-col (X+s) t

theorem mass_eq {i : ℕ} (hi : 2 ≤ i) :
    mass i = 1/(d i:ℝ)-1/(d (i+1):ℝ) := by
  rw [mass,δval hi]
  have h0 := dr hi
  have h1 := dr (show 2 ≤ i+1 by omega)
  field_simp
  simp only [d,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem mass_sum {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun t => mass (t+n)) (1/(d n:ℝ)) := by
  have hs : Summable (fun t => 1/(d (t+n):ℝ)) := by
    apply ((hasSum_nat_add_iff' (n-2)).mpr dsum).summable.congr
    intro t;rw [show t+(n-2)+2=t+n by omega]
  have hx := hs.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hs.hasSum)
  rw [sum_range_one,zero_add,sub_sub_cancel] at hx
  apply hx.congr_fun
  intro t;rw [mass_eq (by omega),show t+1+n=t+n+1 by omega]

theorem jump_sum (s : ℝ) : HasSum (jump s) (J (X+s)-J X) := by
  have hm := mass_sum (le_refl 2)
  have h : (1:ℝ)/d 2 = 1 := by norm_num [d,Nat.factorial]
  rw [h] at hm
  convert (((hm.mul_left s).add (colsum X).hasSum).sub (colsum (X+s)).hasSum) using 1
  · rfl
  · unfold J F;ring

theorem jump_formula (s : ℝ) (t : ℕ) :
    jump s t = δ (t+2)*(s*((t+2).factorial:ℝ)+r 1 (t+2) -
      Int.fract (r 1 (t+2)+(t+2).factorial*s)) := by
  have hi : 2 ≤ t+2 := by omega
  unfold jump mass col
  rw [mul_add ((t+2).factorial:ℝ),←Int.fract_fract_add,fractX hi]
  ring

theorem jump_zero {n t : ℕ} (ht : t+2 < n) {s : ℝ} (hs : n.factorial*|s| ≤ 1) :
    jump s t = 0 := by
  have hi : 2 ≤ t+2 := by omega
  have hv : (((t+2:ℕ):ℝ)+1)*|((t+2).factorial:ℝ)*s| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < ((t+2).factorial:ℝ)),←mul_assoc,
      ←Nat.cast_succ,←Nat.cast_mul,←Nat.factorial_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hs
    exact_mod_cast Nat.factorial_le ht
  have hw : |((t+2).factorial:ℝ)*s| < r 1 (t+2) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((t+2:ℕ):ℝ)+1)
    linarith [r_step (t+2),ρpos (t+2+1)]
  have hb := abs_lt.mp hw
  have he : Int.fract (r 1 (t+2)+(t+2).factorial*s) =
      r 1 (t+2)+(t+2).factorial*s :=
    Int.fract_eq_self.mpr ⟨by linarith,by linarith [ρhalf hi]⟩
  rw [jump_formula,he]
  ring

theorem jump_bound {n t : ℕ} (ht : n ≤ t+2) {s : ℝ} (hs : n.factorial*|s| ≤ 1) :
    ‖jump s t‖ ≤ (2/(n.factorial:ℝ))*mass (t+2) := by
  have hi : 2 ≤ t+2 := by omega
  have hd := δpos hi
  rw [jump_formula,Real.norm_eq_abs,abs_mul,abs_of_pos hd,mass,
    ←mul_assoc,mul_comm _ (δ (t+2)),add_sub_assoc]
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply le_trans (abs_add_le _ _)
  have hx : (n.factorial:ℝ) ≤ (t+2).factorial := by exact_mod_cast Nat.factorial_le ht
  have hv : |r 1 (t+2)-Int.fract (r 1 (t+2)+(t+2).factorial*s)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (r 1 (t+2)+(t+2).factorial*s),
      Int.fract_lt_one (r 1 (t+2)+(t+2).factorial*s),ρpos (t+2),ρhalf hi]
  rw [abs_mul,abs_of_pos (by positivity : 0 < ((t+2).factorial:ℝ))]
  apply le_trans (add_le_add_right hv _)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ((t+2).factorial:ℝ))]

theorem contact {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : n.factorial*|s| ≤ 1) :
    |J (X+s)-J X| ≤ 2/(n.factorial:ℝ)*(1/(d n:ℝ)) := by
  have h := (hasSum_nat_add_iff' (n-2)).mpr (jump_sum s)
  rw [Finset.sum_eq_zero (fun t ht => jump_zero (by rw [mem_range] at ht;omega) hs),sub_zero] at h
  rw [←h.tsum_eq,←Real.norm_eq_abs]
  apply tsum_of_norm_bounded ((mass_sum hn).mul_left _)
  intro t
  rw [show t+n=t+(n-2)+2 by omega]
  exact jump_bound (by omega) hs

#print axioms mass_sum
#print axioms jump_sum
#print axioms contact
end
end E68.Mirror
