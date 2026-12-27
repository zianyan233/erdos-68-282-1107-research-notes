import GroupSep
import GroupCut

namespace E68.Grouped
open Finset HahnSeries
noncomputable section
set_option maxHeartbeats 1700000

abbrev Idx := Σ _ : ℕ, ℕ

def nodes (d : ℕ → ℕ) (J : Finset ℕ) : Finset Idx :=
  J.sigma (fun i => range (d i))

def rt (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
def node (d : ℕ → ℕ) (j : Idx) : Series :=
  single (level d j.1) ((rt (d j.1)) ^ j.2)
def unitW (d : ℕ → ℕ) (j : Idx) : Series := single 0 (d j.1:ℂ)⁻¹

theorem root_is {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (rt n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem rt_nz (n k : ℕ) : rt n ^ k ≠ 0 := pow_ne_zero k (Complex.exp_ne_zero _)

theorem node_size (d : ℕ → ℕ) (j : Idx) :
    sizeH.w (node d j) = Real.exp (-(level d j.1)) :=
  size_atom _ (rt_nz _ _)

variable {d : ℕ → ℕ} {J I : Finset ℕ} {j : Idx}
theorem mem_nodes : j ∈ nodes d J ↔ j.1 ∈ J ∧ j.2 < d j.1 := by
  simp [nodes]

theorem unit_size (hj : j ∈ nodes d J) : sizeH.w (unitW d j) = 1 := by
  have hn := (Nat.zero_le _).trans_lt (mem_nodes.mp hj).2
  rw [unitW,size_atom _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')),neg_zero,Real.exp_zero]

theorem nodes_clean (d : ℕ → ℕ) (h : ∀ i ∈ J, 2 ≤ i) :
    Clean sizeH (nodes d J) (node d) := by
  constructor
  · intro i _
    rw [node_size]
    exact Real.exp_pos _
  · intro j hj
    obtain ⟨hj1,hj2⟩ := mem_nodes.mp hj
    rw [node_size,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (lvl_pos (h _ hj1) ((Nat.zero_le _).trans_lt hj2))
  rintro ⟨i,b⟩ ⟨j,c⟩ hi hj hn
  obtain ⟨hi1,hi2⟩ := mem_nodes.mp hi
  obtain ⟨hj1,hj2⟩ := mem_nodes.mp hj
  apply distance (rt_nz _ _) (rt_nz _ _)
  intro he
  have ha : i=j := lvl_inj (h _ hi1) (h _ hj1) ((Nat.zero_le _).trans_lt hi2)
    ((Nat.zero_le _).trans_lt hj2) he
  subst j
  intro hp
  have hh : b=c := (root_is ((Nat.zero_le _).trans_lt hi2)).pow_inj hi2 hj2 hp
  exact hn (by rw [hh])

theorem nodes_sub (d : ℕ → ℕ) (h : I ⊆ J) : nodes d I ⊆ nodes d J := by
  intro i hi
  exact mem_nodes.mpr ⟨h (mem_nodes.mp hi).1,(mem_nodes.mp hi).2⟩

theorem nodes_tail (d : ℕ → ℕ)
    (hs : ∀ i ∈ I, ∀ j ∈ J, j ∉ I → level d i < level d j) :
    ∀ j ∈ nodes d J, j ∉ nodes d I → ∀ i ∈ nodes d I,
      sizeH.w (node d j) < sizeH.w (node d i) := by
  intro j hj hn i hi
  obtain ⟨hj1,hj2⟩ := mem_nodes.mp hj
  rw [node_size,node_size,Real.exp_lt_exp,neg_lt_neg_iff]
  exact hs _ (mem_nodes.mp hi).1 _ hj1 fun he => hn (mem_nodes.mpr ⟨he,hj2⟩)

theorem nodes_card (d : ℕ → ℕ) (J : Finset ℕ) :
    #(nodes d J) = ∑ i ∈ J, d i := by simp [nodes]

#print axioms nodes_clean
#print axioms nodes_tail
end
end E68.Grouped
