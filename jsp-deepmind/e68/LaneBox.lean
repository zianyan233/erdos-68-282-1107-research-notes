import LaneZoom
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1400000

def boxIndex (x : ℝ) {W : ℕ} (hw : 0 < W) : Fin W :=
  ⟨(⌊W*x⌋ % (W:ℤ)).toNat,by
    have : (0:ℤ)<W := by exact_mod_cast hw
    have := Int.emod_lt_of_pos ⌊W*x⌋ this;omega⟩

theorem in_box {x y : ℝ} {W : ℕ} (hw : 0 < W) (h : boxIndex x hw = boxIndex y hw) :
    ∃ z : ℤ, W * |z + (x-y)| < 1 := by
  have hp : (0:ℤ)<W := by exact_mod_cast hw
  have hh := congrArg Fin.val h
  dsimp only [boxIndex] at hh
  have hx := Int.emod_nonneg ⌊W*x⌋ hp.ne'
  have hy := Int.emod_nonneg ⌊W*y⌋ hp.ne'
  have he : ⌊W*x⌋ % (W:ℤ) = ⌊W*y⌋ % (W:ℤ) := by omega
  have h1 := Int.emod_add_mul_ediv ⌊W*x⌋ (W:ℤ)
  have h2 := Int.emod_add_mul_ediv ⌊W*y⌋ (W:ℤ)
  let z := ⌊W*y⌋ / (W:ℤ) - ⌊W*x⌋ / (W:ℤ)
  have hz : (W:ℤ)*z = ⌊W*y⌋ - ⌊W*x⌋ := by
    unfold z;rw [mul_sub];omega
  have hz' : (W:ℝ)*z = (⌊W*y⌋:ℝ) - ⌊W*x⌋ := by exact_mod_cast hz
  refine ⟨z,?_⟩
  rw [←abs_of_nonneg (Nat.cast_nonneg W : 0 ≤ (W:ℝ)),←abs_mul,abs_lt]
  constructor <;> linarith only [hz',Int.floor_le (W*x),Int.lt_floor_add_one (W*x),
    Int.floor_le (W*y),Int.lt_floor_add_one (W*y)]

variable {ι : Type} [Fintype ι]
def Small {ι : Type} (H : ι → ℕ) (a : ι → ℤ) :=
  (∃ i, a i ≠ 0) ∧ ∀ i, |a i| ≤ H i

theorem pigeon {W b : ℕ} (H : ι → ℕ) (K : ℕ → ι → ℝ) (hw : 0 < W)
    (hs : W^(b+1) < ∏ i, (H i+1)) :
    ∃ a : ι → ℤ, Small H a ∧ ∀ n ≤ b, ∃ z : ℤ,
      W * |z + ∑ i, a i * K n i| < 1 := by
  classical
  let A := (i : ι) → Fin (H i+1)
  let v (x : A) (n : ℕ) : ℝ := ∑ i, ((x i).val:ℝ) * K n i
  let φ (x : A) (n : Fin (b+1)) := boxIndex (v x n.val) hw
  have hc : Fintype.card (Fin (b+1) → Fin W) < Fintype.card A := by
    simpa only [A,Fintype.card_fun,Fintype.card_fin,Fintype.card_pi] using hs
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hc
  refine ⟨fun i => ((x i).val:ℤ) - (y i).val,⟨?_,?_⟩,?_⟩
  · by_contra! h
    exact hne (funext fun i => Fin.ext (by have := h i;omega))
  · intro i
    have := (x i).isLt;have := (y i).isLt;dsimp only;rw [abs_le];omega
  · intro n hn
    obtain ⟨z,hz⟩ := in_box hw (congrFun he ⟨n,by omega⟩)
    refine ⟨z,?_⟩
    simpa only [v,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib] using hz

#print axioms in_box
#print axioms pigeon
end
end E68.Lane
