import ConicLift

/-! 按 (e:f) 区分立方射线上的正整数四元组，清分母与乘共同因子后仍无重。 -/
namespace Erdos1107.Conic

structure Mark (m b p : ℕ) where
  c : ℕ
  a : ℤ
  e : ℕ
  f : ℕ
  s : ℤ
  r : ℤ
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ
  sign : a=1 ∨ a= -1
  param : (m:ℤ)=b+a
  pc : 0<c
  pb : 0<b
  pf : 0<f
  px : 0<x
  py : 0<y
  pz : 0<z
  pt : 0<t
  root : Q a b e f s r=(c:ℤ)*p
  eqX : X a b e f s r=(c:ℤ)*x
  eqY : Y a b e f s r=(c:ℤ)*y
  eqZ : Z a b e f s r=(c:ℤ)*z
  eqW : W a b e f s r=(c:ℤ)*b*t

namespace Mark
variable {m b p : ℕ}

def vector (q : Mark m b p) (d : ℕ) :=
  (q.x*d,q.y*d,q.z*d,q.t*d)

theorem solution (q : Mark m b p) (d : ℕ) :
    (q.x*d)^3+(q.y*d)^3+(q.z*d)^3+b^4*(q.t*d)^3=m*(p*d)^3 := by
  have hi := parametrization q.a b q.e q.f q.s q.r q.sign
  rw [q.root,q.eqX,q.eqY,q.eqZ,q.eqW,← q.param] at hi
  have hp := q.pc
  have hn : (q.c:ℤ)^3 ≠ 0 := by positivity
  have he : (q.x:ℤ)^3+q.y^3+q.z^3+(b:ℤ)^4*q.t^3=(m:ℤ)*p^3 := by
    apply mul_left_cancel₀ hn
    linear_combination hi
  have hf : q.x^3+q.y^3+q.z^3+b^4*q.t^3=m*p^3 := by exact_mod_cast he
  rw [mul_pow p,←mul_assoc,←hf]
  ring

theorem ratio (q : Mark m b p) :
    (q.f:ℤ)*(q.x+q.y)=q.e*((p:ℤ)-b*q.t) := by
  have hc := q.pc
  have he :
      (q.f:ℤ)*(X q.a b q.e q.f q.s q.r+Y q.a b q.e q.f q.s q.r)=
      q.e*(Q q.a b q.e q.f q.s q.r-W q.a b q.e q.f q.s q.r) := by
    unfold X Y W;ring
  rw [q.root,q.eqX,q.eqY,q.eqW] at he
  apply mul_left_cancel₀ (show (q.c:ℤ) ≠ 0 by positivity)
  linear_combination he

theorem distinct {q u : Mark m b p} (h : q.e*u.f≠u.e*q.f)
    {d : ℕ} (hd : 0<d) : q.vector d ≠ u.vector d := by
  intro he
  simp only [vector,Prod.mk.injEq] at he
  have hx := Nat.eq_of_mul_eq_mul_right hd he.1
  have hy := Nat.eq_of_mul_eq_mul_right hd he.2.1
  have ht := Nat.eq_of_mul_eq_mul_right hd he.2.2.2
  have hv := q.ratio
  rw [hx,hy,ht] at hv
  have hh : (q.e:ℤ)*u.f=u.e*q.f := by
    have hu := u.px
    apply mul_right_cancel₀ (show (u.x:ℤ)+u.y≠0 by positivity)
    linear_combination (q.e:ℤ)*u.ratio - (u.e:ℤ)*hv
  exact h (by exact_mod_cast hh)

theorem witnesses {ι : Type*} (P : ι → Mark m b p)
    (hs : ∀ i j, i≠j → (P i).e*(P j).f≠(P j).e*(P i).f)
    {d : ℕ} (hd : 0<d) :
    Function.Injective (fun i => (P i).vector d) ∧
    ∀ i, SumOfRPowerful 3 (m*(p*d)^3) ∧
      (P i).x*d>0 ∧ (P i).y*d>0 ∧ (P i).z*d>0 ∧ (P i).t*d>0 ∧
      ((P i).x*d)^3+((P i).y*d)^3+((P i).z*d)^3+b^4*((P i).t*d)^3=m*(p*d)^3 := by
  refine ⟨fun i j he => by_contra (fun hn => distinct (hs i j hn) hd he),?_⟩
  intro i
  have hx := Nat.mul_pos (P i).px hd
  have hy := Nat.mul_pos (P i).py hd
  have hz := Nat.mul_pos (P i).pz hd
  have ht := Nat.mul_pos (P i).pt hd
  exact ⟨original (b:=b) ⟨(P i).pb,_,_,_,_,hx,hy,hz,ht,(P i).solution d⟩,
    hx,hy,hz,ht,(P i).solution d⟩

#print axioms solution
#print axioms ratio
#print axioms distinct
#print axioms witnesses
end Mark
end Erdos1107.Conic
