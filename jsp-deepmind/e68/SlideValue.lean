import SlideSum
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1300000

def Reads (f : Series) (x : ℝ) := HasSum (fun t => (↑(PowerSeries.coeff t f:ℚ):ℝ)) x

variable {K : ℕ} {a : Key K}

theorem reads_one : Reads 1 1 := by
  apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
  intro t;by_cases ht : t=0 <;> simp [PowerSeries.coeff_one,ht]

def grid (u : ℕ → ℕ) (a : Key K) : ℝ :=
  if height a = 0 then 1 else
    ((N u a).factorial:ℝ)*Frame.I (height a) (pos a)

theorem shifted (u : ℕ → ℕ) (a : Key K) :
    ∃ z : ℤ, (height a = 0 → z = 0) ∧ Reads (cutG u a) (grid u a - z) := by
  by_cases h : height a = 0
  · rw [(root_iff _).mp h]
    exact ⟨0,fun _ => rfl,by simpa [root_cutG,grid,height_root] using reads_one⟩
  have hp := pos_lt a h
  obtain ⟨z,hz⟩ := deleted hp (N u a)
  refine ⟨z,fun e => (h e).elim,?_⟩
  rw [Reads,←hasSum_nat_add_iff' 1,sum_range_one,shift_coeff u h,ite_eq_left rfl,
    Rat.cast_zero,sub_zero,grid,ite_eq_right h,←hz,←mul_sub]
  have hu := (hasSum_nat_add_iff' (N u a+1)).mpr (atom_series hp)
  apply (hu.mul_left ((N u a).factorial:ℝ)).congr_fun
  intro j
  rw [shift_coeff u h,ite_eq_right (Nat.succ_ne_zero _),Rat.cast_mul,Rat.cast_natCast,
    show N u a+(j+1) = j+(N u a+1) by omega]

theorem everywhere (u : ℕ → ℕ) (K : ℕ) :
    ∃ z : Key K → ℤ, z (root K) = 0 ∧
      ∀ a, Reads (cutG u a) (grid u a - z a) := by
  choose z h0 he using shifted u (K:=K)
  exact ⟨z,h0 _ rfl,he⟩

#print axioms shifted
#print axioms everywhere
end
end E68.Slide
