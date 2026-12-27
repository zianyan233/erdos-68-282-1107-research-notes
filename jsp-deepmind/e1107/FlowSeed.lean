import FlowCount
import NodeElim
import Mathlib.Tactic.IntervalCases

/-! 六节点全正、精确七矩与三根投影的逐项证书。 -/
namespace Erdos1107.Flow
open NodeFour

def seed : List (ℚ×ℚ) := [
  (-237/245,2422225260175/41122415321856),
  (-273/395,2400488623269875/11361374793209034),
  (-1/5,22395875/91471776),
  (1/7,103346243/797839104),
  (11/21,30471477561/132634219904),
  (9/10,3995187200/31783613301)]

def g (j : ℕ) (x : ℚ) : ℚ :=
  ((seed.take j ++ seed.drop (j+3)).map (fun v => x-v.1)).prod

def entry (j : ℕ) := seed[j]?.getD (0,0)

def triple (j : ℕ) : Prop :=
  let a := (entry j).1
  let b := (entry (j+1)).1
  let c := (entry (j+2)).1
  let A := (entry j).2 * g j a * ((b-a)*(a-c))^4
  let B := (entry (j+1)).2 * g j b * ((b-a)*(b-c))^4
  let C := (entry (j+2)).2 * g j c * ((b-c)*(c-a))^4
  A≠0 ∧ A*(co j).b=B*(co j).a ∧ A*(co j).c=C*(co j).a

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
theorem positive : (seed.all fun v => decide (-1<v.1 ∧ v.1<1 ∧ 0<v.2)) ∧
    ( (List.range 5).all fun i => decide ((entry i).1<(entry (i+1)).1)) := by
  decide +kernel

theorem seed_exact (i : ℕ) (h : i≤7) :
    seq seed i = if i%2=0 then 1/((i:ℚ)+1) else 0 := by
  interval_cases i <;> decide +kernel

theorem coefficients (j : ℕ) (h : j<4) : triple j := by
  interval_cases j <;> unfold triple <;> dsimp only <;> decide +kernel

#print axioms positive
#print axioms seed_exact
#print axioms coefficients
end Erdos1107.Flow
