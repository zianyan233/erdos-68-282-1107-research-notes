import SlideJoin
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1250000

def bound (K n r H J L : ℕ) (B E : ℝ) : Prop :=
  let k := dim K-1
  let h : ℝ := U K n r H J
  1 ≤ E*(k.factorial*h^k) + k*(V K n r H J L*(k.factorial*(B*h^(k-1))))

variable {K n r H J L : ℕ} {u : ℕ → ℕ}

theorem grid_root (u : ℕ → ℕ) (K : ℕ) : grid u (root K) = 1 := by
  simp [grid,height_root]

theorem joint_grid (hu : Fits u K n) (ha : Allow K n r H J L)
    {b : Key K → ℤ} (hb : b ≠ 0) {B : ℝ} (hh : ∀ i, i ≠ root K → |(b i:ℝ)| ≤ B) :
    bound K n r H J L B |Pair (grid u) b| := by
  classical
  let k := dim K-1
  let g : Fin (k+1) ≃ Key K :=
    (Fintype.equivFinOfCardEq (by exact (Nat.sub_add_cancel (dim_pos K)).symm)).symm
  let e := g.trans (Equiv.swap (g 0) (root K))
  have he : e 0 = root K := by simp [e]
  obtain ⟨z,h0,hy⟩ := everywhere u K
  obtain ⟨c,hc,hs,hpair⟩ := offset (grid_root u K) h0 hb
  rw [←hpair]
  apply (net hu ha hy).shear e _ hc
  · rw [he]
    exact fun i hi => by rw [hs i hi]; exact hh i hi
  · simp [he,h0,grid_root]

theorem bound.lower {B E : ℝ} (h : bound K n r H J L B E)
    (hs : (dim K-1:ℕ)*(V K n r H J L*((dim K-1).factorial*
       (B*(U K n r H J:ℝ)^(dim K-1-1)))) ≤ 1/2) :
    1/2 ≤ E*((dim K-1).factorial*(U K n r H J:ℝ)^(dim K-1)) := by
  unfold bound at h
  dsimp only at h
  linarith

#print axioms joint_grid
#print axioms bound.lower
end
end E68.Slide
