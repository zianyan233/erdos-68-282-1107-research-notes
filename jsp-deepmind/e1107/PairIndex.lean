import ReturnKernel
import Mathlib.Algebra.BigOperators.Fin
/-! BA1：p 处切约束的 r−1 份指标，显式右逆和计数。 -/
namespace Erdos1107.PairIndex
open Finset
variable {q n : ℕ} [NeZero q]

def Plane (n q : ℕ) := {z : Fin (n+1) → ZMod q // ∑ i, z i=0}

def tail : Plane n q ≃ (Fin n → ZMod q) where
  toFun z i := z.val i.succ
  invFun f := ⟨Fin.cons (-∑ i, f i) f,by simp [Fin.sum_univ_succ]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    have hz := z.property
    rw [Fin.sum_univ_succ] at hz
    cases i using Fin.cases with
    | zero => simpa using (eq_neg_of_add_eq_zero_left hz).symm
    | succ j => simp
  right_inv f := by funext i; simp

theorem count : Nat.card (Plane n q)=q^n := by
  rw [Nat.card_congr tail, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]

abbrev Vec (n q : ℕ) := Fin (n+1) → ZMod q
def direction (a b : Vec n q) (u : Vec n q × Vec n q) (i : Fin (n+1)) :=
  a i*u.1 i-b i*u.2 i

def Tangent (a b : Vec n q) := {u : Vec n q × Vec n q // ∑ i, direction a b u i=0}

def project (a b : Vec n q) (u : Tangent a b) : Plane n q :=
  ⟨direction a b u.val,u.property⟩

omit [NeZero q] in
theorem onto {a b : Vec n q} (ha : ∀ i, IsUnit (a i)) :
    Function.Surjective (project a b) := by
  intro z
  let u : Vec n q × Vec n q := (fun i => ↑((ha i).unit⁻¹)*z.val i,fun _ => 0)
  have he : direction a b u = z.val := by
    funext i
    dsimp [direction,u]
    rw [←mul_assoc]
    have e : a i * ↑((ha i).unit⁻¹) = 1 := (ha i).unit.val_inv
    rw [e,one_mul,mul_zero,sub_zero]
  refine ⟨⟨u,by rw [he]; exact z.property⟩,?_⟩
  exact Subtype.ext he

theorem image_count {a b : Vec n q} (ha : ∀ i, IsUnit (a i)) :
    Nat.card (Set.range (project a b)) = q^n := by
  rw [(onto ha).range_eq, Nat.card_univ]
  exact count

#print axioms tail
#print axioms count
#print axioms onto
#print axioms image_count
end Erdos1107.PairIndex
