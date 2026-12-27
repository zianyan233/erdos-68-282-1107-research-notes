import SharedWindow

/-! 真分数核验不作为假设；下面是整数的独立恒等式。 -/
namespace Erdos1107.Shared
set_option maxHeartbeats 4000000 in
def rule8 : Rule 8 where
  D := 5876738366276749285395385920
  C := 5288218632111558847375265562803739887604091008
  rows :=
    [⟨80649136575854,50,1⟩,
     ⟨1707821260826775317289,7,1⟩,
     ⟨710380554219,109,41⟩,
     ⟨8109034364195768466,14,9⟩,
     ⟨467224681424975048659,7,5⟩,
     ⟨218507822193104809344,9,8⟩,
     ⟨1673534411185855948023253113,1,1⟩]
  pd := by decide
  pc := by decide
  length := by decide
  valid := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Node.good <;> decide +kernel
  eqn := by
    intro X T
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Node.term]
    ring

theorem original8 {m H : ℕ} (hm : 0<m) (h : rule8.bound*m^24<H) :
    SumOfRPowerful 8 (m*H^9) :=
  rule8.original (by decide) hm h

#print axioms rule8
#print axioms original8
end Erdos1107.Shared
