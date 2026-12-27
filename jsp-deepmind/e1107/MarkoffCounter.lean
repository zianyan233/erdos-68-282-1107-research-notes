import MarkoffSum
import Mathlib.Tactic.IntervalCases
/-! 不能把单素数根和假设换成一般合数，即使倍乘的素数不除原靶。 -/
namespace Erdos1107.Descent

private def err (x : ℤ) := (x-5)^2*(x+10)

private lemma limit (x : ℕ) : 0 ≤ err x ∧ (err x = 0 ∨ err x = 14 ∨ err x = 16 ∨ 22 < err x) := by
  have hx : (0:ℤ) ≤ x := by omega
  constructor
  · unfold err
    positivity
  · by_cases h : x ≤ 6
    · interval_cases x <;> decide
    · right;right;right
      have e : 4 ≤ ((x:ℤ)-5)^2 := by nlinarith [show (7:ℤ)≤x by omega]
      unfold err
      nlinarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (x:ℤ)+10 by omega),
        show (7:ℤ)≤x by omega]

theorem no_21 : ¬ FourAt 21 597 := by
  rintro ⟨a,b,c,d,h,e⟩
  have ee : (a:ℤ)^3+b^3+c^3+d^3=597 := by exact_mod_cast e
  have hs : (a:ℤ)+b+c+d=21 := by omega
  have ht : err a+err b+err c+err d=22 := by
    unfold err
    linear_combination ee-75*hs
  have ha := limit a
  have hb := limit b
  have hc := limit c
  have hd := limit d
  omega

theorem composite_failure : FourAt (21*7) (597*7^3) ∧ ¬ FourAt 21 597 :=
  ⟨⟨34,34,36,43,by decide,by decide⟩,no_21⟩

theorem not_an_exception : SumOfRPowerful 3 597 := by
  refine ⟨[5^3,6^3,2^8],by decide,?_,by decide⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact full_pow _ _
  · exact full_pow _ _
  · exact Nat.full_of_le_full 3 _ (by decide : 3≤8) (full_pow 2 8)

#print axioms composite_failure
#print axioms not_an_exception
end Erdos1107.Descent
