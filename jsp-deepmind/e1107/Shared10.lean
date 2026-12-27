import SharedWindow

/-! 真分数核验不作为假设；下面是整数的独立恒等式。 -/
namespace Erdos1107.Shared
set_option maxHeartbeats 4000000 in
def rule10 : Rule 10 where
  D := 30195479599756214301125568000
  C := 117452322998560440455143859312050981532673417600
  rows :=
    [⟨6957190525149234586346387400,1,0⟩,
     ⟨50905482185697931,15,1⟩,
     ⟨42508171908724106,15,2⟩,
     ⟨418275,209,58⟩,
     ⟨75654560115272080492329600,2,1⟩,
     ⟨418275,209,151⟩,
     ⟨42508171908724106,15,13⟩,
     ⟨50905482185697931,15,14⟩,
     ⟨6957190525149234586346387400,1,1⟩]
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

theorem original10 {m H : ℕ} (hm : 0<m) (h : rule10.bound*m^30<H) :
    SumOfRPowerful 10 (m*H^11) :=
  rule10.original (by decide) hm h

#print axioms rule10
#print axioms original10
end Erdos1107.Shared
