import WeaveLink
namespace E68.Crown.Patch
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime] {A B : ZMod p} {g h n J d : ℕ}

def cutoff (d : ℕ) : ℕ :=
  let D := 8*d*d
  4*d + 4*D + ∑ g ∈ range (4*d), ∑ h ∈ range (4*D), (expense g h D + need g h D)

theorem quad (hp2 : 2 < p) (ha : A ≠ 0) (hp : n ≤ p)
    (hd : 0 < d) (hi : cutoff d ≤ n) (hj : cutoff d ≤ J) :
    d*(∑ k ∈ range J,(positions p A B n k).card) ≤ n*J := by
  let D := 8*d*d
  have ht : 0 < D := by unfold D;positivity
  have hw : 4*d+4*D ≤ cutoff d := Nat.le_add_right _ _
  apply grid hd (by omega) (fun _ => filter_subset _ _)
  intro g hg
  apply grid ht (by omega) (fun _ => (filter_subset _ _).trans (filter_subset _ _))
  intro h hh
  have hu : expense g h D + need g h D ≤ cutoff d := by
    let f (a b : ℕ) := expense a b D + need a b D
    have h1 := single_le_sum (f:=f g) (fun _ _ => Nat.zero_le _) (mem_range.mpr hh)
    have h2 := single_le_sum (f:=fun j => ∑ b ∈ range (4*D),f j b)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hg)
    exact (h1.trans h2).trans (Nat.le_add_left _ _)
  exact low hp2 ha hp ht (by omega : expense g h D ≤ n) (by omega)

#print axioms quad
end
end E68.Crown.Patch
