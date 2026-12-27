import Mathlib.Data.List.Basic

/-! 模 4 的六个射影剩余类。每转一步消掉一个有理节点。
  各步保存连续矩，非零判定以最末两个矩为准。 -/
namespace Erdos1107.NodeFour
def types : List (ℕ×ℕ) := [(0,1),(1,1),(2,1),(3,1),(1,0),(1,2)]

def step (v : ℕ×ℕ) (M : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (v.1*x+v.2*y)%4) M M.tail

def test : ℕ → List ℕ → Bool
  | 0, M => M != [0,0]
  | n+1, M => types.all (fun v => test n (step v M))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem obstruction :
    test 2 [0,2,0,1] && test 3 [0,2,0,1,0] && test 4 [0,2,0,1,0,2] &&
    test 5 [0,2,0,1,0,2,0] := by decide +kernel

#print axioms obstruction
end Erdos1107.NodeFour
