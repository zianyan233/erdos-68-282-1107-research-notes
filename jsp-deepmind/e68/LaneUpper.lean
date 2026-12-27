import LaneMass
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] {F Z : Ser} {b W : ℕ}
theorem upper (hu : Undo F Z) (D : ℝ) (A : Deck ι) (hw : 0 < W) (H : ι → ℕ)
    (hs : W^(b+1) < ∏ i, (H i+1)) (hf : mass (b+1) F ≤ 1) :
    ∃ a : ι → ℤ, Small H a ∧ ∃ z : Row, z 0 = 0 ∧
      (∀ n > b+1, z n = 0) ∧
      (∀ n ≤ b+1, W * |coeff n (atS Z (signal F D A z a))| < 1) ∧
      W * mass (b+1) (signal F D A z a) ≤ b+1 := by
  classical
  obtain ⟨a,ha,ha'⟩ := pigeon H (fun n i => matrix F Z D A (n+1) i) hw hs
  choose! p hp using ha'
  let z : Row := fun n => if n=0 ∨ b+1<n then 0 else p (n-1)
  have hz : z 0 = 0 := by simp [z]
  let G := signal F D A z a
  have ht : coeff 0 (atS Z G) = 0 := by
    rw [show G = signal F D A z a from rfl,decode hu,hz]
    simp [vanish hu]
  have he (n : ℕ) (hn : n ≤ b+1) : W * |coeff n (atS Z G)| < 1 := by
    cases n with
    | zero => simp [ht]
    | succ n =>
      rw [show G = signal F D A z a from rfl,decode hu]
      have h : z (n+1) = p n := by simp [z,show ¬ b+1<n+1 by omega]
      rw [h]; exact hp n (by omega)
  refine ⟨a,ha,z,hz,fun n hn => by simp [z,hn],he,?_⟩
  apply (mul_le_mul_of_nonneg_left (contract hu hf G) (Nat.cast_nonneg W)).trans
  rw [mass,sum_range_succ',ht,abs_zero,add_zero,mul_sum]
  calc
    _ ≤ ∑ _ ∈ range (b+1), (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact (he (i+1) (by have := mem_range.mp hi;omega)).le
    _ = _ := by simp

theorem window [LinearOrder ι] (hu : Undo F Z) (D : ℝ) (A : Deck ι) (hw : 0 < W)
    (H : ι → ℕ) (hs : W^(b+1) < ∏ i, (H i+1)) (hf : mass (b+1) F ≤ 1)
    {time : ι → ℕ} (hl : Lanes H (matrix F Z D A) time) (ht : ∀ i, time i ≤ b+1) :
    ∃ a : ι → ℤ, Small H a ∧ ∃ z : Row, z 0 = 0 ∧
      (∀ n > b+1, z n = 0) ∧ 0 < mass (b+1) (signal F D A z a) ∧
      W * mass (b+1) (signal F D A z a) ≤ b+1 ∧
      ∃ i, a i ≠ 0 ∧ (∀ j, a j ≠ 0 → j ≤ i) ∧
        W * |matrix F Z D A (time i) i| < 2 := by
  obtain ⟨a,ha,z,hz,hb,hd,he⟩ := upper hu D A hw H hs hf
  obtain ⟨i,hi,hk,ht'⟩ := detect hl ha z
  rw [←decode hu] at ht'
  have hp := (hl.lead i).trans_le ht'
  have hm : 0 < mass (time i) (signal F D A z a) := by
    have hh := (AF3 hu (signal F D A z a) (time i))
    by_contra! hn
    rw [le_antisymm hn (nn _ _),zero_mul] at hh
    linarith
  refine ⟨a,ha,z,hz,hb,hm.trans_le (mass_mono (ht i) _),he,i,hi,hk,?_⟩
  linarith only [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg W),hd (time i) (ht i)]

#print axioms upper
#print axioms window
end
end E68.Lane
