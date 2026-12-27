import MeshPair
import Mathlib.Basic.Real.Basic
namespace E68.Mesh
open Polynomial Finset
noncomputable section
variable {α β : Type} [DecidableEq α]

structure Word (α : Type) where
  c : ℚ
  j : ℕ
  l : List α

def high (n : α → ℕ) (l : List α) := (l.map n).sum
def low (n : α → ℕ) (l : List α) := (l.map n).sum
def cost (n : α → ℝ) (l : List α) := (l.map n).sum

namespace Rule
variable (g : Rule α) (M : ℕ)

def read (l : List α) : R := (l.map (g.port M)).prod

theorem read_cap (n : α → ℕ)
    (hc : ∀ u i, i ≤ M → u = g.hi i ∨ u = g.lo i → i+1 ≤ n u)
    (l : List α) : (g.read M l).natDegree ≤ high n l := by
  induction l with
  | nil => simp [read,high]
  | cons u l ih =>
    change (g.port M u * g.read M l).natDegree ≤ n u + high n l
    exact natDegree_mul_le.trans (Nat.add_le_add (g.cap M u _ (hc u)) ih)

theorem read_floor (n : α → ℕ)
    (hc : ∀ u i, i ≤ M → u = g.hi i ∨ u = g.lo i → n u ≤ i)
    (l : List α) : (X:R)^low n l ∣ g.read M l := by
  induction l with
  | nil => simp [read,low]
  | cons u l ih =>
    change (X:R)^(n u + low n l) ∣ g.port M u * g.read M l
    rw [pow_add]
    exact mul_dvd_mul (g.floor M u _ (hc u)) ih

theorem read_one (l : List α) : (g.read M l).eval 1 = if l = [] then 1 else 0 := by
  cases l <;> simp [read,level]

def mark (h : ℕ) (w : Word α) : R :=
  if w.j+w.l.length=h then C w.c * g.read M w.l else 0

def markPure (h : ℕ) (w : Word α) : ℚ :=
  if w.j = h ∧ w.l = [] then w.c else 0

theorem markEval (h : ℕ) (w : Word α) :
    (g.mark M h w).eval 1 = markPure h w := by
  cases w with
  | mk c j l =>
    cases l with
    | nil =>
      by_cases e : j = h <;> simp [mark,read,markPure,e]
    | cons u l =>
      by_cases e : j+(u::l).length = h <;>
        simp [List.length_cons] at e <;> simp [mark,markPure,read_one,e]

variable [Fintype α]

def subst (h : ℕ) (w : Word α) : R :=
  g.mark M h w * (∑ u, (g.idx u:R) * g.port M u)^w.j

theorem subst_mod (h : ℕ) (w : Word α) :
    (X:R)^(M+1) ∣ g.mark M h w - g.subst M h w := by
  rw [subst,total]
  have hd : (X:R)^(M+1) ∣ 1^w.j - (1-X^(M+1))^w.j := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    rw [sub_sub_cancel]
  simpa [mul_sub] using dvd_mul_of_dvd_right hd (g.mark M h w)

#print axioms read_cap
#print axioms read_floor
#print axioms markEval
#print axioms subst_mod
end Rule

omit [DecidableEq α] in
theorem cost_estimate (n : α → ℕ) (w : α → ℝ) (L : ℝ)
    (ha : ∀ u, w u ≤ (9/10:ℝ) * n u + L)
    (l : List α) : cost w l ≤ (9/10:ℝ) * low n l + L * l.length := by
  induction l with
  | nil => simp [cost,low]
  | cons u l ih =>
    simp only [cost, low, List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith [ha u]

#print axioms cost_estimate
end
end E68.Mesh
