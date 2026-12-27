import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

namespace Erdos1107.Flow
variable {K : Type*} [Field K]

lemma collision {A B C x : K} (ha : A*x^3 = -C) (hb : B*(1-x)^3 = -C) :
    (A*B+B*C+C*A)^3 = 27*(A*B*C)^2 := by
  have h : A*B+B*C+C*A = 3*(A*B)*x*(1-x) := by
    linear_combination B*ha+A*hb
  have e : (A*x^3)*(B*(1-x)^3)=C^2 := by rw [ha,hb];ring
  rw [h]
  linear_combination 27*(A*B)^2*e

lemma rank {A B C x y z : K} (hc : C ≠ 0)
    (hs : (A*B+B*C+C*A)^3 ≠ 27*(A*B*C)^2)
    (h₁ : A*(x*y*z) = -C) (h₂ : B*((1-x)*(1-y)*(1-z)) = -C) :
    (y*z)*((1-x)*(1-z)) ≠ (x*z)*((1-y)*(1-z)) ∨
    (x*z)*((1-x)*(1-y)) ≠ (x*y)*((1-x)*(1-z)) := by
  have hn := neg_ne_zero.mpr hc
  have u : x ≠ 0 ∧ z ≠ 0 := by
    have h : A*(x*y*z) ≠ 0 := h₁ ▸ hn
    simp only [ne_eq,mul_eq_zero,not_or] at h
    exact ⟨h.2.1.1,h.2.2⟩
  have v : 1-x ≠ 0 ∧ 1-z ≠ 0 := by
    have h : B*((1-x)*(1-y)*(1-z)) ≠ 0 := h₂ ▸ hn
    simp only [ne_eq,mul_eq_zero,not_or] at h
    exact ⟨h.2.1.1,h.2.2⟩
  by_contra! h
  have hx : z*(1-z)*(y-x)=0 := by linear_combination h.1
  have hz : x*(1-x)*(z-y)=0 := by linear_combination h.2
  have ex := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (mul_ne_zero u.2 v.2))
  have ez := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero u.1 v.1))
  subst z
  subst y
  apply hs
  apply collision (x:=x)
  · rw [←h₁];ring
  · rw [←h₂];ring

theorem double_zero {A B C s : K}
    (h : A*s^4+B*(s-1)^4+C=0) (hd : A*s^3+B*(s-1)^3=0) :
    (A*B+B*C+C*A)^3 = 27*(A*B*C)^2 := by
  apply collision (x:=s)
  · linear_combination h-(s-1)*hd
  · linear_combination h-s*hd

theorem square_form (u v : K) :
    u^4+(u+v)^4+v^4=2*(u^2+u*v+v^2)^2 := by ring

theorem at_zero {r s t : K} (h : (r+s)*(s+t) = s^2)
    :
    ∃ x y : K, (x≠0 ∨ y≠0) ∧ (r+s)*x=s*y ∧ s*x=(s+t)*y := by
  by_cases hs : s=0
  · simp only [hs,add_zero,zero_add,zero_pow (by decide : 2≠0),mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [hs,h],by simp [hs]⟩
    · exact ⟨0,1,Or.inr one_ne_zero,by simp [hs],by simp [hs,h]⟩
  exact ⟨s,r+s,Or.inl hs,mul_comm _ _,by rw [mul_comm (s+t),h,pow_two]⟩

theorem unique {r s t x y u v : K} (hn : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0)
    (hx : (r+s)*x=s*y) (hy : s*x=(s+t)*y)
    (hu : (r+s)*u=s*v) (hv : s*u=(s+t)*v) : x*v=y*u := by
  have h : s*(x*v-y*u)=0 := by linear_combination v*hy-y*hv
  by_contra hne
  have hs := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hr : r*(x*v-y*u)=0 := by linear_combination v*hx-y*hu-h
  have ht : t*(x*v-y*u)=0 := by linear_combination u*hy-x*hv-h
  exact hn.elim (fun h => h ((mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr hne))) (fun hh => hh.elim (fun h => h hs)
      (fun h => h ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hne))))

#print axioms unique
#print axioms collision
#print axioms rank
#print axioms double_zero
#print axioms square_form
#print axioms at_zero
end Erdos1107.Flow
