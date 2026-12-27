import WedgeCell
namespace E68.Wedge
open Finset E68.Bins
set_option maxHeartbeats 900000

def Good {r l : ℕ} (U : Fin r → ℕ) (K : Fin l → Fin r → ℕ)
    (N : Fin l → ℕ) (W : ℕ) (w : Fin l → Bool) :=
  ∏ i, count (w i) (N i) W (cap U (K i)) < ∏ j, (U j+1)

theorem pigeon {r l W : ℕ} {U : Fin r → ℕ} {K : Fin l → Fin r → ℕ}
    {N : Fin l → ℕ} {w : Fin l → Bool}
    (hn : ∀ i, 0 < N i) (hw : 0 < W) (h : Good U K N W w) :
    ∃ (a : Fin r → ℤ) (p : Fin l → ℤ), (∃ j, a j ≠ 0) ∧ (∀ j, |a j| ≤ U j) ∧
      ∀ i, (w i = false → p i=0) ∧
      W * |(∑ j, a j * K i j) - (N i:ℤ)*p i| < N i ∧
      (N i ≤ W → ∑ j, a j * K i j = (N i:ℤ)*p i) := by
  let A := (j : Fin r) → Fin (U j+1)
  let B := (i : Fin l) → Fin (count (w i) (N i) W (cap U (K i)))
  let v (x : A) (i : Fin l) := ∑ j, (x j).val * K i j
  have hv (x : A) (i : Fin l) : v x i ≤ cap U (K i) := by
    apply sum_le_sum
    intro j _
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (x j).isLt)
  let g (x : A) : B := fun i =>
    ⟨key (w i) (N i) W (v x i), key_lt (hn i) hw (hv x i) (w i)⟩
  have hc : Fintype.card B < Fintype.card A := by
    simpa only [Good,A,B,Fintype.card_pi,Fintype.card_fin] using h
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  refine ⟨fun j => ((x j).val:ℤ)-(y j).val,
    fun i => (off (w i) (N i) (v x i):ℤ)-off (w i) (N i) (v y i),?_,?_,?_⟩
  · by_contra! hc
    exact hne (funext fun j => Fin.ext (by have := hc j;omega))
  · intro j
    have := (x j).isLt; have := (y j).isLt
    dsimp only;rw [abs_le];omega
  · intro i
    have hk : key (w i) (N i) W (v x i)=key (w i) (N i) W (v y i) :=
      congrArg Fin.val (congrFun he i)
    refine ⟨fun hh => by simp [off,hh],?_,?_⟩
    · simpa only [v,Nat.cast_sum,Nat.cast_mul,sub_mul,sum_sub_distrib] using near (hn i) (w i) hk
    · intro hh
      simpa only [v,Nat.cast_sum,Nat.cast_mul,sub_mul,sum_sub_distrib] using
        integer (hn i) (w i) hk hh

#print axioms pigeon
end E68.Wedge
