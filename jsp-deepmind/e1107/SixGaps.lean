import TinySix
import ContactTen
import FlatCheap
/-! 从原定义直接证明：每个已核小漏点，乘任何充分大的六次幂均可表。 -/
namespace Erdos1107.Flex
open Nat Filter

lemma split_gaps : ∀ m ∈ gaps3, m ∈ Chart.TinySix.roots ∨ m ∈ Contact.more ∨
    m=975 ∨ m=1821 := by decide +kernel

theorem all_gaps_six {m : ℕ} (hm : m ∈ gaps3) :
    ¬SumOfRPowerful 3 m ∧ ∀ᶠ H in atTop, PositiveFour (m*H^6) := by
  constructor
  · have h : ∀ n ∈ gaps3, n≤10000 := by decide
    exact fun he => (exact_10000 m (h m hm)).mp he hm
  rcases split_gaps m hm with h|h|h
  · filter_upwards [eventually_ge_atTop 4294967296] with H hH
    exact (Chart.TinySix.lift h hH).2
  · exact Contact.additional h
  filter_upwards [eventually_ge_atTop (27*54000^7*m^2)] with H hH
  refine Flat.sixth_cheap ?_ ?_ ?_ ?_ hH <;> rcases h with rfl|rfl <;> decide

lemma times_six {m : ℕ} (h : SumOfRPowerful 3 m) (H : ℕ) :
    SumOfRPowerful 3 (m*H^6) := by
  obtain ⟨s,hl,hf,he⟩ := h
  refine ⟨s.map (· * H^6),by simpa,?_,?_⟩
  · intro n hn
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
    exact full_mul (hf z hz) (full_of_le_full _ _ (by decide : 3≤6) (full_pow _ _))
  · rw [←he]
    clear he hl hf
    induction s with
    | nil => simp
    | cons a s ih => simp only [List.map_cons,List.sum_cons,add_mul,ih]

theorem through_10000 {m : ℕ} (hm : m≤10000) :
    ∀ᶠ H in atTop, SumOfRPowerful 3 (m*H^6) := by
  by_cases h : m ∈ gaps3
  · exact (all_gaps_six h).2.mono (fun _ => positive_goal)
  filter_upwards with H
  exact times_six ((exact_10000 m hm).mpr h) H

#print axioms split_gaps
#print axioms all_gaps_six
#print axioms times_six
#print axioms through_10000
end Erdos1107.Flex
