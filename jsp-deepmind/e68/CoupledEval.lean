import CoupledSpan
namespace E68.Coupled
open Finset Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1700000

variable {K N L : ℕ} {P : Row (Key K)}

def root (K : ℕ) : Key K := ⟨(0,0),Or.inl ⟨rfl,rfl⟩⟩
def dim (K : ℕ) := Fintype.card (Key K)

theorem root_G (K : ℕ) : G (root K) = 1 := by
  simp [G,height,root]

theorem dim_pos (K : ℕ) : 0 < dim K :=
  Fintype.card_pos_iff.mpr ⟨root K⟩

theorem joint_eval (hd : ∀ a, (P a).natDegree ≤ N) (hn : P ≠ 0)
    (h : quiet (jet G P) L) (hl : cost N (dim K - 1) < L)
    {v : Key K → ℚ} (hv : v ≠ 0) :
    ∃ m < dim K + (cost N (dim K) - L), test v (tower (bigSys K) P m) ≠ 0 := by
  have hf := joint hd hn h hl
  rw [Nat.sub_add_cancel (dim_pos K)] at hf
  by_contra! he
  exact hv (span_test rfl (solves_G K) (root K) (root_G K) hd h hf he)

#print axioms root_G
#print axioms joint_eval
end
end E68.Coupled
