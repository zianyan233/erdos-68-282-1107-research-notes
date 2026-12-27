import MarkoffStep
/-! 落地的奇性和模八公式，不能直接假定反解的四个数已整除。 -/
namespace Erdos1107.Descent

theorem eight {a : ℤ} (ha : Odd a) : ∃ t : ℤ, a^2=8*t+1 := by
  rw [Int.odd_iff] at ha
  have h : ∃ u : ℤ, a=4*u+1 ∨ a=4*u-1 := by
    by_cases h : a%4=1
    · exact ⟨a/4,Or.inl (by omega)⟩
    · exact ⟨a/4+1,Or.inr (by omega)⟩
  obtain ⟨u,h1|h2⟩ := h
  · exact ⟨2*u^2+u,by rw [h1]; ring⟩
  · exact ⟨2*u^2-u,by rw [h2]; ring⟩

theorem odd_triple {A B C : ℤ} (ha : Odd A) (hb : Odd B) (hc : Odd C) :
    4 ∣ A*B*C+A+B+C := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := hc
  exact ⟨2*a*b*c+a*b+a*c+b*c+a+b+c+1,by ring⟩

theorem four_div {p A B C n : ℤ} (hp : Odd p) (ha : Odd A) (hb : Odd B) (hc : Odd C)
    (he : 3*form p A B C=16*n-p^3) : 4 ∣ p+A+B+C := by
  obtain ⟨u,hu⟩ := eight hp
  obtain ⟨a,ea⟩ := eight ha
  obtain ⟨b,eb⟩ := eight hb
  obtain ⟨c,ec⟩ := eight hc
  unfold form at he
  have h1 : 2*(p-A*B*C)=8*(2*n-p*u-3*p*(a+b+c)-p-A*B*C) := by
    linear_combination he-p*hu-3*p*(ea+eb+ec)
  have h2 := odd_triple ha hb hc
  omega

theorem inverse {p A B C n : ℤ} (hp : Odd p) (ha : Odd A) (hb : Odd B) (hc : Odd C)
    (he : 3*form p A B C=16*n-p^3) (h : |A|+|B|+|C| < p) :
    ∃ a b c d : ℤ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a+b+c+d=p ∧ a^3+b^3+c^3+d^3=n := by
  have h0 := four_div hp ha hb hc he
  have h1 := four_div hp ha hb.neg hc.neg (n:=n) (by unfold form at *; linear_combination he)
  have h2 := four_div hp ha.neg hb hc.neg (n:=n) (by unfold form at *; linear_combination he)
  have h3 := four_div hp ha.neg hb.neg hc (n:=n) (by unfold form at *; linear_combination he)
  obtain ⟨a,e0⟩ := h0
  obtain ⟨b,e1⟩ := h1
  obtain ⟨c,e2⟩ := h2
  obtain ⟨d,e3⟩ := h3
  have a1 := le_abs_self A
  have a2 := neg_le_abs A
  have b1 := le_abs_self B
  have b2 := neg_le_abs B
  have c1 := le_abs_self C
  have c2 := neg_le_abs C
  refine ⟨a,b,c,d,by omega,by omega,by omega,by omega,by omega,?_⟩
  have eq : (4*a)^3+(4*b)^3+(4*c)^3+(4*d)^3=64*n := by
    rw [←e0,←e1,←e2,←e3]
    unfold form at he
    linear_combination 4*he
  linarith only [eq]

#print axioms eight
#print axioms four_div
#print axioms inverse
end Erdos1107.Descent
