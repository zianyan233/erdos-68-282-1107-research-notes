import CrownPack
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace E68.Arc
noncomputable section
set_option maxHeartbeats 1400000

def dif (h : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := f x - f (x+h)

def step : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], f => f
  | h::l, f => dif h (step l f)

theorem shift (l : List ℕ) (h : ℕ) (f : ℕ → ℝ) : dif h (step l f) = step l (dif h f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [step,step,← ih]
    funext x
    simp only [dif]
    rw [show x+h+a=x+a+h by omega]
    ring

theorem plus (l : List ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    step l (fun y => f y + g y) x = step l f x + step l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [step,dif,ih]
    ring

theorem scale (l : List ℕ) (a : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    step l (fun y => a * f y) x = a * step l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih =>
    simp only [step,dif,ih]
    ring

def kern : List ℕ → ℕ → ℝ
  | [], _ => 1
  | t::ts, x => ((x:ℝ)+t)⁻¹ * kern ts x

theorem split (ts us : List ℕ) (h t x : ℕ) (ht : 0 < t) :
    dif h (kern (t::ts)) x * kern us x =
    h * kern (t::(t+h)::(ts++us)) x +
    dif h (kern ts) x * kern ((t+h)::us) x := by
  have ha (v : List ℕ) : kern (v ++ us) x = kern v x * kern us x := by
    induction v with
    | nil => simp [kern]
    | cons j v ih => simp [kern,ih,mul_assoc]
  simp only [dif,kern,ha]
  push_cast
  field_simp
  ring

#print axioms shift
#print axioms split
end
end E68.Arc
