import NodeElim
import Mathlib.Tactic.IntervalCases

/-! 在三到六阶，少于 r 个有理节点的求积不可能精确到 r 次。 -/
namespace Erdos1107.NodeFour

def base : List ℕ := [0,2,0,1,0,2,0]

lemma initial {r : ℕ} (hr : 3≤r) (hu : r≤6) : test (r-1) (base.take (r+1)) := by
  obtain ⟨⟨⟨h3,h4⟩,h5⟩,h6⟩ := (by simpa only [Bool.and_eq_true] using obstruction :
    ((test 2 [0,2,0,1] ∧ test 3 [0,2,0,1,0]) ∧ test 4 [0,2,0,1,0,2]) ∧
     test 5 [0,2,0,1,0,2,0])
  interval_cases r
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem bound {r : ℕ} (hr : 3≤r) (hu : r≤6) (L : List (ℚ×ℚ))
    (h : ∀ j : ℕ, j≤r → seq L j = 420/((j:ℚ)+1)) :
    r ≤ L.length := by
  by_contra hl
  have hm : (base.take (r+1)).length=r-1+2 := by
    rw [List.length_take,show base.length=7 by rfl];omega
  apply incompatible (r-1) _ L hm (by omega) (initial hr hu)
  intro i hi
  have hi' : i≤r := by omega
  rw [h i hi',List.getElem_take]
  have : i ≤ 6 := by omega
  refine ⟨(420/(i+1):ℕ),?_⟩
  interval_cases i <;> norm_num [base]

def reweight (L : List (ℚ×ℚ)) (t : ℚ) : List (ℚ×ℚ) :=
  L.map (fun v => (v.1,t*v.2))

lemma multiply (L : List (ℚ×ℚ)) (t : ℚ) (i : ℕ) :
    seq (reweight L t) i=t*seq L i := by
  induction L with
  | nil => simp [reweight,seq]
  | cons v L ih =>
    obtain ⟨x,w⟩ := v
    change t*w*x^i+seq (reweight L t) i=_
    rw [ih,seq]
    ring

theorem impossible {r : ℕ} (hr : 3≤r) (hu : r≤6) (L : List (ℚ×ℚ))
    (hl : L.length<r) :
    ¬ ∀ j : ℕ, j≤r → seq L j = 1/((j:ℚ)+1) := by
  intro h
  have ht := bound hr hu (reweight L 420) (fun j hj => by
    rw [multiply,h j hj,←mul_div_assoc,mul_one])
  simp only [reweight,List.length_map] at ht
  omega

#print axioms initial
#print axioms bound
#print axioms impossible
end Erdos1107.NodeFour
