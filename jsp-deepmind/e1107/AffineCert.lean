import FlexArc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 固定四个满系数的二元三次式，验四个系数即可给全体参数的原文目标。 -/
namespace Erdos1107.Affine
open Nat Flex

structure Row where
  c : ℕ
  a : ℕ
  b : ℕ

def Row.eval (p : Row) (t u : ℕ) := p.c*(p.a*t+p.b*u)^3

def Row.valid (p : Row) : Prop :=
  0 < p.c ∧ 0 < p.b ∧ ∃ x y z : ℕ, p.c=x^3*y^4*z^5

theorem Row.full {p : Row} (h : p.valid) (t u : ℕ) (hu : 0 < u) :
    0 < p.eval t u ∧ Full 3 (p.eval t u) := by
  obtain ⟨hc,hb,x,y,z,he⟩ := h
  unfold Row.eval
  refine ⟨by positivity,full_mul ?_ (full_pow _ 3)⟩
  rw [he]
  exact full_mul (full_mul (full_pow _ 3)
      (full_of_le_full 3 _ (by decide : 3 ≤ 4) (full_pow _ 4)))
    (full_of_le_full 3 _ (by decide : 3 ≤ 5) (full_pow _ 5))

def Row.moment (p : Row) (j : ℕ) := p.c*p.a^(3-j)*p.b^j

def mom (p q r s : Row) (j : ℕ) :=
  p.moment j+q.moment j+r.moment j+s.moment j

theorem expansion (p q r s : Row) (t u : ℕ) :
    p.eval t u+q.eval t u+r.eval t u+s.eval t u =
    mom p q r s 0*t^3 + 3*mom p q r s 1*t^2*u +
    3*mom p q r s 2*t*u^2+mom p q r s 3*u^3 := by
  norm_num [Row.eval,mom,Row.moment]
  ring

theorem lane {p q r s : Row} {a b d f : ℕ}
    (hp : p.valid) (hq : q.valid) (hr : r.valid) (hs : s.valid)
    (h0 : mom p q r s 0 = a^3)
    (h1 : mom p q r s 1 = a^2*b)
    (h2 : 3*mom p q r s 2 = 3*a*b^2+d*a)
    (h3 : mom p q r s 3 = b^3+d*b+f)
    (t u : ℕ) (hu : 0<u) :
    PositiveFour ((a*t+b*u)^3+d*(a*t+b*u)*u^2+f*u^3) := by
  obtain ⟨ep,fp⟩ := Row.full hp t u hu
  obtain ⟨eq,fq⟩ := Row.full hq t u hu
  obtain ⟨er,fr⟩ := Row.full hr t u hu
  obtain ⟨es,fs⟩ := Row.full hs t u hu
  refine ⟨_,_,_,_,ep,eq,er,es,fp,fq,fr,fs,?_⟩
  rw [expansion,h0,h1,h2,h3]
  ring

#print axioms Row.full
#print axioms expansion
#print axioms lane
end Erdos1107.Affine
