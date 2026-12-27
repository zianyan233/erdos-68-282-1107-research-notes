import SharedWindow

/-! 真分数核验不作为假设；下面是整数的独立恒等式。 -/
namespace Erdos1107.Shared
set_option maxHeartbeats 4000000 in
def rule7 : Rule 7 where
  D := 2535441494040
  C := 103398600200893452
  rows :=
    [⟨1133905779279,1,0⟩,
     ⟨3321,21,4⟩,
     ⟨35876617532,2,1⟩,
     ⟨38844,14,9⟩,
     ⟨229957,11,10⟩,
     ⟨110553261,1,2⟩]
  pd := by decide
  pc := by decide
  length := by decide
  valid := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Node.good <;> decide +kernel
  eqn := by
    intro X T
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Node.term]
    ring

theorem original7 {m H : ℕ} (hm : 0<m) (h : rule7.bound*m^21<H) :
    SumOfRPowerful 7 (m*H^8) :=
  rule7.original (by decide) hm h

#print axioms rule7
#print axioms original7
end Erdos1107.Shared
