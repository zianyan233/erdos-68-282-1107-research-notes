import SharedWindow

/-! 真分数核验不作为假设；下面是整数的独立恒等式。 -/
namespace Erdos1107.Shared
set_option maxHeartbeats 4000000 in
def rule9 : Rule 9 where
  D := 954721932661728000
  C := 28992323443324164432069000
  rows :=
    [⟨303143314373050371,1,0⟩,
     ⟨4370823875,9,1⟩,
     ⟨16082,37,12⟩,
     ⟨291386840,11,5⟩,
     ⟨291386840,11,6⟩,
     ⟨16082,37,25⟩,
     ⟨4370823875,9,8⟩,
     ⟨303143314373050371,1,1⟩]
  pd := by decide
  pc := by decide
  length := by decide
  valid := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Node.good <;> decide +kernel
  eqn := by
    intro X T
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Node.term]
    ring

theorem original9 {m H : ℕ} (hm : 0<m) (h : rule9.bound*m^27<H) :
    SumOfRPowerful 9 (m*H^10) :=
  rule9.original (by decide) hm h

#print axioms rule9
#print axioms original9
end Erdos1107.Shared
