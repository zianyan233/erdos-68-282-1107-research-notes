import BalancedShape
namespace Erdos1107.BalancedShape
variable {S g a b c A B C L : ℤ}

/-- 斜率关键界，不要求首项系数有界。 -/
theorem lower (h : Shape S g a b c A B C L) (hs : 0<S) (hg : 0<g) (hl : L≠0) :
    S^9 ≤ g*(64*L)^6 := by
  obtain ⟨e,_,_,_,he⟩ := invariant h hs
  have hne : 3*S*e*(b^2-a^2) ≠ 0 := he ▸ mul_ne_zero (by positivity) hl
  have hplus : a+b ≠ 0 := by
    intro hp
    have heq : b = -a := by omega
    apply hne
    rw [heq]
    ring
  have he0 : e ≠ 0 := fun hx => hne (by rw [hx]; ring)
  have h1 : g^2 ≤ 16*(a+b)^6 := by
    apply Int.le_of_dvd (by positivity)
    rw [show 16*(a+b)^6 = (4*(a+b)^3)^2 by ring]
    exact pow_dvd_pow_of_dvd (divide h hs) 2
  have h2 : (g*S)^3 ≤ (a-b)^6 := by
    rw [show (a-b)^6=((a-b)^2)^3 by ring]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [h.quad,sq_nonneg (a+b)]
  have h3 : 16 ≤ (3*e)^6 := by
    have h4 : 1≤e^2 := by
      have ht : 0 < e^2 := by positivity
      omega
    rw [show (3*e)^6=(9*e^2)^3 by ring]
    exact le_trans (show (16:ℤ)≤9^3 by decide)
      (pow_le_pow_left₀ (by decide) (by omega) 3)
  apply le_of_mul_le_mul_left _ (show 0 < g^5 by positivity)
  calc
    g^5*S^9 = g^2*(g*S)^3*S^6 := by ring
    _ ≤ 16*(a+b)^6*(a-b)^6*S^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ ≤ (3*e)^6*(a+b)^6*(a-b)^6*S^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)) (by positivity)
    _ = (3*S*e*(b^2-a^2))^6 := by ring
    _ = g^5*(g*(64*L)^6) := by rw [←he]; ring

/-- 三个等距点均非负、每根至多 S；窗口进一步放大步长下界。 -/
theorem window {x y r : ℤ} (h : Shape S g a b c A B C L) (hs : 0<S)
    (hg : 0<g) (hl : L≠0) (hx : 0≤x)
    (hu : x+y*r+g*r^2≤S) (hv : x-y*r+g*r^2≤S) :
    S^8*r^2 ≤ (64*L)^6 := by
  have hh : g*r^2≤S := by omega
  apply le_of_mul_le_mul_left _ hg
  calc
    g*(S^8*r^2)=S^8*(g*r^2) := by ring
    _ ≤ S^8*S := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = S^9 := by ring
    _ ≤ _ := lower h hs hg hl

#print axioms lower
#print axioms window
end Erdos1107.BalancedShape
