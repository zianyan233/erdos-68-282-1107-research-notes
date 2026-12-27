import FrontCorner
import TransDen

namespace E68.Phase
open E68.Differences E68.Front E68.Hyper E68.Transfer Finset
noncomputable section
set_option maxHeartbeats 1300000

def base (m : ℕ) := ((m+1).factorial:ℝ)
def cap (m : ℕ) : ℝ := 1+2/((m:ℝ)+2)+4/base m

structure Tape (f : ℕ → ℝ) (A C : ℝ) : Prop where
  large : 2 ≤ A
  one : 1 ≤ C
  low : ∀ k : ℕ, 1 / A^(k+1) ≤ f k
  high : ∀ k : ℕ, f k ≤ C / A^(k+1)

theorem Tape.pos {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C) (k : ℕ) : 0 < f k := by
  have h : 0 < A := by linarith [hf.large]
  exact lt_of_lt_of_le (by positivity) (hf.low k)

def x (m k : ℕ) : ℝ := layer (k+1) m
def y (m k : ℕ) : ℝ := resid m k

theorem base_large {m : ℕ} (hm : 2 ≤ m) : 2 ≤ base m := by
  unfold base;exact_mod_cast (le_trans (by omega : 2 ≤ m+1) (Nat.self_le_factorial _))

theorem cap_one (m : ℕ) : 1 ≤ cap m := by
  have h : 0 < base m := by unfold base;positivity
  rw [cap,add_assoc];exact le_add_of_nonneg_right (by positivity)

theorem cap_le {m : ℕ} (hm : 3 ≤ m) : cap m ≤ 2 := by
  have h : (16:ℝ) ≤ base m := by
    unfold base
    exact_mod_cast (le_trans (by decide : 16 ≤ Nat.factorial 4) (Nat.factorial_le (by omega)))
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 2/((m:ℝ)+2) ≤ 2/5 := by gcongr;linarith
  have h₂ : 4/base m ≤ 4/16 := by gcongr
  unfold cap;linarith

theorem sandwich {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    1 / (base m)^(k+1) ≤ x m k ∧ x m k ≤ y m k ∧ y m k ≤ cap m / (base m)^(k+1) := by
  have hm' : 1 ≤ m := by omega
  have hx : x m k ≤ y m k := by
    rw [x,y,res_step hm']
    exact le_add_of_nonneg_right (res_le hm' _).1.le
  have hl : 1 / (base m)^(k+1) ≤ x m k := by
    rw [x,layer_step (Nat.succ_pos _),base]
    apply le_add_of_nonneg_right
    unfold layer;apply tsum_nonneg;intro i;positivity
  refine ⟨hl,hx,?_⟩
  have h := bound_corner (n:=m+1) (t:=k+1) (by norm_num : (0:ℝ) ≤ 1) (by omega) (by omega)
  simp only [corner,point,Nat.add_sub_cancel,one_mul,Nat.cast_add,Nat.cast_one] at h
  have ht : 2/((m:ℝ)+1+1)^(k+1) ≤ 2/((m:ℝ)+2) := by
    have ht' : 1 ≤ (m:ℝ)+1+1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    gcongr
    exact (le_of_eq (by ring : (m:ℝ)+2 = (m:ℝ)+1+1)).trans
      (le_self_pow₀ ht' (by omega))
  unfold y cap base
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add_left ht (4 / ((m+1).factorial:ℝ))) (show 0 ≤ 1 / ((m+1).factorial:ℝ)^(k+1) by positivity)
  have h3 := (le_abs_self _).trans (h.trans hh)
  refine (sub_le_iff_le_add.mp h3).trans (le_of_eq ?_)
  ring

theorem x_tape {m : ℕ} (hm : 2 ≤ m) : Tape (x m) (base m) (cap m) :=
  ⟨base_large hm, cap_one _,fun i => (sandwich hm i).1,
    fun i => (sandwich hm i).2.1.trans (sandwich hm i).2.2⟩

theorem y_tape {m : ℕ} (hm : 2 ≤ m) : Tape (y m) (base m) (cap m) :=
  ⟨base_large hm,cap_one _,fun i => (sandwich hm i).1.trans (sandwich hm i).2.1,
    fun i => (sandwich hm i).2.2⟩

theorem split_x {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    S = (H m:ℝ) + (∑ i ∈ range K, x m i) + y m K := by
  have hd : (d m:ℝ) ≠ 0 := (E68.Stair.dr hm).ne'
  have h := E68.Transfer.split hm
  rw [E68.Stair.cTail, Rat.cast_mul, Rat.cast_natCast,←mul_sub] at h
  have he := mul_left_cancel₀ hd h
  rw [res_split (by omega) K] at he
  unfold x y;linear_combination -he

end
#print axioms x_tape
#print axioms y_tape
#print axioms split_x
end E68.Phase
