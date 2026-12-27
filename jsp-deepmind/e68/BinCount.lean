import Tail
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-! M 的整数盒。θ 给各行可接受的严格上界；θ=1 时为精确消去。 -/
namespace E68.Bins
open Finset
set_option maxHeartbeats 750000

def cap {r : ℕ} (U b : Fin r → ℕ) := ∑ j, U j * b j

theorem boxes {r l : ℕ} (U : Fin r → ℕ) (b : Fin l → Fin r → ℕ)
    (θ : Fin l → ℕ) (hp : ∀ i, 0 < θ i)
    (hs : ∏ i, (cap U (b i) / θ i + 1) < ∏ j, (U j + 1)) :
    ∃ a : Fin r → ℤ, (∃ j, a j ≠ 0) ∧ (∀ j, |a j| ≤ U j) ∧
      ∀ i, |∑ j, a j * b i j| < (θ i:ℤ) := by
  let A := (j : Fin r) → Fin (U j + 1)
  let B := (i : Fin l) → Fin (cap U (b i) / θ i + 1)
  let val (x : A) (i : Fin l) := ∑ j, (x j).val * b i j
  have hval (x : A) (i : Fin l) : val x i ≤ cap U (b i) := by
    apply sum_le_sum
    intro j _
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (x j).isLt)
  let map : A → B := fun x i => ⟨val x i / θ i, Nat.lt_succ_of_le
    (Nat.div_le_div_right (hval x i))⟩
  have hcard : Fintype.card B < Fintype.card A := by
    dsimp [A,B]
    simpa only [Fintype.card_pi,Fintype.card_fin] using hs
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt map hcard
  refine ⟨fun j => ((x j).val:ℤ) - (y j).val,?_,?_,?_⟩
  · by_contra! h
    apply hne
    funext j
    exact Fin.ext (by have := h j; omega)
  · intro j
    have hx := (x j).isLt
    have hy := (y j).isLt
    dsimp only
    rw [abs_le]
    omega
  · intro i
    have hd : val x i / θ i = val y i / θ i := congrArg Fin.val (congrFun hxy i)
    have hm := Nat.mod_add_div (val x i) (θ i)
    have hn := Nat.mod_add_div (val y i) (θ i)
    rw [hd] at hm
    have hx := Nat.mod_lt (val x i) (hp i)
    have hy := Nat.mod_lt (val y i) (hp i)
    simp only [sub_mul,sum_sub_distrib]
    have hu : |(val x i:ℤ) - (val y i:ℤ)| < (θ i:ℤ) := by rw [abs_lt];omega
    simpa only [val,Nat.cast_sum,Nat.cast_mul] using hu

def panel (T : ℕ) (b : ℕ → ℕ) (i : Fin T) (j : Fin (T+1)) :=
  b (T+(i.val+1)-j.val)

theorem block {T : ℕ} (U : Fin (T+1) → ℕ) (b : ℕ → ℕ)
    (θ : Fin T → ℕ) (hp : ∀ i, 0 < θ i)
    (hs : ∏ i, (cap U (panel T b i) / θ i + 1) < ∏ j, (U j + 1)) :
    ∃ a : Fin (T+1) → ℤ, (∃ j, a j ≠ 0) ∧ (∀ j, |a j| ≤ U j) ∧
      ∀ i, |∑ j, a j * panel T b i j| < (θ i:ℤ) :=
  boxes U (panel T b) θ hp hs

#print axioms boxes
#print axioms block
end E68.Bins
