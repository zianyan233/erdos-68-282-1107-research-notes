import WeaveWall
import WeaveQuad
namespace E68.Crown.Patch
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1450000
abbrev Ix (g h : ℕ) :=
  (Fin (g+1) × Fin (g+1) × Fin (h+1)) ⊕ (Fin (g+1) × Fin (h+1) × Fin (h+1))
variable {p : ℕ} [hp : Fact p.Prime] {g h i : ℕ}
def wt (A B : ZMod p) : Ix g h → ZMod p
 | .inl (u,v,_) => (if u=v then A else 0) - B
 | .inr (_,v,w) => -((if v=w then A else 0) + B)

def idx : Ix g h → ℕ × ℕ × ℕ
 | .inl (u,v,w) => (u,v,g+1+w.val)
 | .inr (u,v,w) => (u,g+1+v.val,g+1+w.val)
def node (p : ℕ) [Fact p.Prime] (j : Ix g h) :=
  chain p 0 (idx j).1 * chain p 0 (idx j).2.1 * chain p 0 (idx j).2.2
def value (p : ℕ) [Fact p.Prime] (i : ℕ) (j : Ix g h) :=
  base p i (idx j).1 * base p i (idx j).2.1 * base p i (idx j).2.2

theorem deg (a : ℕ) : (chain p 0 a).natDegree=a := by
  rw [chain,natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]

theorem nz (a : ℕ) : chain p 0 a ≠ 0 := by
  unfold chain
  apply Finset.prod_ne_zero_iff.mpr
  exact fun _ _ => (monic_X_add_C _).ne_zero

theorem grades (j : Ix g h) :
    (node p j).natDegree = (idx j).1 + (idx j).2.1 + (idx j).2.2 := by
  rw [node,natDegree_mul (mul_ne_zero (nz _) (nz _)) (nz _),
    natDegree_mul (nz _) (nz _),deg,deg,deg]

theorem bound (j : Ix g h) : (node p j).natDegree ≤ 3*(g+h+1) := by
  rcases j with ⟨u,v,w⟩|⟨u,v,w⟩ <;> rw [grades] <;> simp only [idx] <;> omega

theorem anchor (hp2 : 2 < p) (A B : ZMod p) (ha : A ≠ 0) (g h : ℕ) :
    ∃ a : Ix g h, wt A B a ≠ 0 ∧ ∀ j : Ix g h, a ≠ j →
        (node p a).natDegree ≠ (node p j).natDegree := by
  by_cases hab : A=B
  · subst B
    have hx : (2:ZMod p) ≠ 0 := by
      have h' : ¬p ∣ 2 := fun he => not_le_of_gt hp2 (Nat.le_of_dvd (by decide) he)
      simpa using (show (↑(2:ℕ):ZMod p) ≠ 0 by rw [Ne,ZMod.natCast_eq_zero_iff];exact h')
    refine ⟨.inr (Fin.last _, Fin.last _, Fin.last _),?_,?_⟩
    · have : A+A≠0 := by rw [←two_mul];exact mul_ne_zero hx ha
      simpa only [wt,ite_true] using (neg_ne_zero.mpr this)
    rintro (⟨u,v,w⟩|⟨u,v,w⟩) he <;>
      simp only [grades,idx,Fin.val_last] <;> simp [Fin.ext_iff] at he <;> omega
  refine ⟨.inl (0,0,0),?_,?_⟩
  · simpa [wt,sub_ne_zero] using hab
  rintro (⟨u,v,w⟩|⟨u,v,w⟩) he <;>
    simp only [grades,idx,Fin.val_zero] <;> simp [Fin.ext_iff] at he <;> omega

#print axioms grades
#print axioms anchor
end
end E68.Crown.Patch
