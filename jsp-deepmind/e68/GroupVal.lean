import GroupExact
import GroupProduct

namespace E68.Grouped
open Finset
noncomputable section
set_option maxHeartbeats 1800000

variable {p M j : ℕ} {I v : Finset ℕ} {a : ℕ → ℤ}

structure Mass (v : Finset ℕ) (a : ℕ → ℤ) (M : ℕ) : Prop where
  endpt : M ∈ v
  pos : ∀ m ∈ v, 0 < m
  top : ∀ m ∈ v, m ≤ M
  nz : ∀ m ∈ v, a m ≠ 0

structure Initial (p : ℕ) (I : Finset ℕ) : Prop where
  left : ∀ i ∈ I, p ≤ i
  gap : ∀ i ∈ I, ∀ k ≥ p, k ∉ I → level (heightP p) i < level (heightP p) k

/-- AA1(2)，不截掉超出局部圆盘的整条级数，live 的系数对所有大截断值一致。-/
theorem full (hp : p.Prime) (h : Mass v a M) (ht : Initial p I)
    (hj : j ∈ I) (hb : M.factorization p < ∑ i ∈ I, heightP p i) :
    ∃ x, live v a x ∧
      (M:ℝ) * Real.exp (level (heightP p) j) / (∏ i ∈ I, (i.factorial:ℝ))^2 ≤ x := by
  have hi : ∀ i ∈ I, 2 ≤ i := fun _ hi => hp.two_le.trans (ht.left _ hi)
  have hm := h.pos _ h.endpt
  let k : Idx := ⟨j,0⟩
  have hk : k ∈ nodes (heightP p) I :=
    mem_nodes.mpr ⟨hj,height_pos hp (ht.left j hj)⟩
  let T := fee I (heightP p) M k
  have hT := fee_pos hm hi (heightP p) k
  obtain ⟨n,hn⟩ := exists_nat_gt ((M:ℝ)/T)
  let N := n + I.sup id
  have hN : (M:ℝ) < T*N := by
    have h1 := (div_lt_iff₀ hT).mp hn
    rw [mul_comm T]
    exact h1.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.le_add_right n (I.sup id))) hT.le)
  have h1 : I ⊆ Icc p N := by
    intro i he
    exact mem_Icc.mpr ⟨ht.left i he,(Finset.le_sup (f:=id) he).trans (Nat.le_add_left _ _)⟩
  have hd : ∀ i ∈ Icc p N, 0 < heightP p i := fun _ h => height_pos hp (mem_Icc.mp h).1
  obtain ⟨l,hl,_,x,hx,he⟩ := choose_row (b:=countP p) hm h.endpt h.top h.pos h.nz h1
    hi hd (fun i hi k hk => ht.gap i hi k (mem_Icc.mp hk).1) hk hb
  have hw := hN.trans_le (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg N))
  refine ⟨x,lasting hw (hT.trans_le hx) hl hp.two_le h.pos h.top he,?_⟩
  rw [price (fun i hi => height_pos hp (ht.left i hi)) hk] at hx
  exact hx

#print axioms full
end
end E68.Grouped
