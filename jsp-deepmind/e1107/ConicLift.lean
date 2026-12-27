import ConicCore
import Mathlib.Tactic.Positivity

/-! BJ：由固定型返回原题；允许任意分母倍数，无需素性。 -/
namespace Erdos1107.Conic

def Shape (b n : ℕ) : Prop :=
  0 < b ∧ ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧
    x^3+y^3+z^3+b^4*t^3 = n

theorem original {b n : ℕ} (h : Shape b n) : SumOfRPowerful 3 n := by
  obtain ⟨_,x,y,z,t,_,_,_,_,he⟩ := h
  refine ⟨[x^3,y^3,z^3,b^4*t^3],le_rfl,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact full_pow _ _
    · exact full_pow _ _
    · exact full_pow _ _
    · exact full_mul (Nat.full_of_le_full 3 _ (by decide : 3≤4) (full_pow b 4)) (full_pow _ _)
  · simpa [add_assoc] using he

theorem scale {b m p H : ℕ} (h : Shape b (m*p^3)) (hp : p ∣ H) (hH : 0<H) :
    Shape b (m*H^3) := by
  obtain ⟨q,rfl⟩ := hp
  have hq := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (ne_of_gt hH)).2
  obtain ⟨hb,x,y,z,t,hx,hy,hz,ht,he⟩ := h
  exact ⟨hb,x*q,y*q,z*q,t*q,by positivity,by positivity,by positivity,by positivity,
    by rw [mul_pow p q,← mul_assoc,← he]; ring⟩

theorem to_shape (m b p c x y z t : ℕ) (a e f s r : ℤ)
    (ha : a=1 ∨ a= -1) (hm : (m:ℤ)=b+a)
    (hc : 0<c) (hb : 0<b) (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
    (hH : Q a b e f s r = (c:ℤ)*p)
    (hX : X a b e f s r = (c:ℤ)*x)
    (hY : Y a b e f s r = (c:ℤ)*y)
    (hZ : Z a b e f s r = (c:ℤ)*z)
    (hW : W a b e f s r = (c:ℤ)*b*t) :
    Shape b (m*p^3) := by
  have hi := parametrization a b e f s r ha
  rw [hH,hX,hY,hZ,hW,← hm] at hi
  refine ⟨hb,x,y,z,t,hx,hy,hz,ht,?_⟩
  have hn : (c:ℤ)^3 ≠ 0 := by positivity
  have he : (x:ℤ)^3+y^3+z^3+(b:ℤ)^4*t^3=(m:ℤ)*p^3 := by
    apply mul_left_cancel₀ hn
    linear_combination hi
  exact_mod_cast he

theorem certify (m b p c x y z t : ℕ) (a e f s r : ℤ)
    (h : (a=1 ∨ a= -1) ∧ (m:ℤ)=b+a ∧ 0<c ∧ 0<b ∧ 0<x ∧ 0<y ∧ 0<z ∧ 0<t ∧
    Q a b e f s r = (c:ℤ)*p ∧ X a b e f s r = (c:ℤ)*x ∧ Y a b e f s r = (c:ℤ)*y ∧
    Z a b e f s r = (c:ℤ)*z ∧ W a b e f s r = (c:ℤ)*b*t) :
    ∀ H : ℕ, p ∣ H → SumOfRPowerful 3 (m*H^3) := by
  obtain ⟨ha,hm,hc,hb,hx,hy,hz,ht,hH,hX,hY,hZ,hW⟩ := h
  have sh := to_shape m b p c x y z t a e f s r ha hm hc hb hx hy hz ht hH hX hY hZ hW
  intro H hp
  rcases H.eq_zero_or_pos with he | hpos
  · exact ⟨[],by decide,by simp,by simp [he]⟩
  · exact original (scale sh hp hpos)

#print axioms original
#print axioms scale
#print axioms to_shape
#print axioms certify
end Erdos1107.Conic
