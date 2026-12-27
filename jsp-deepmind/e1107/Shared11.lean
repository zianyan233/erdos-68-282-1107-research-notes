import SharedWindow

/-! 真分数核验不作为假设；下面是整数的独立恒等式。 -/
namespace Erdos1107.Shared
set_option maxHeartbeats 4000000 in
def rule11 : Rule 11 where
  D := 7888569045436310986169054640000
  C := 16736956027294862764857999951967264868405962008000
  rows :=
    [⟨1982799299667531857108720409000,1,0⟩,
     ⟨967204161528260689,15,1⟩,
     ⟨807655266265758014,15,2⟩,
     ⟨570375,209,58⟩,
     ⟨10780774816426271470156968000,2,1⟩,
     ⟨570375,209,151⟩,
     ⟨807655266265758014,15,13⟩,
     ⟨967204161528260689,15,14⟩,
     ⟨1982799299667531857108720409000,1,1⟩]
  pd := by decide
  pc := by decide
  length := by decide
  valid := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Node.good <;> decide +kernel
  eqn := by
    intro X T
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Node.term]
    ring

theorem original11 {m H : ℕ} (hm : 0<m) (h : rule11.bound*m^33<H) :
    SumOfRPowerful 11 (m*H^12) :=
  rule11.original (by decide) hm h

#print axioms rule11
#print axioms original11
end Erdos1107.Shared
