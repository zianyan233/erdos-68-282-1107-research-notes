/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import FormalConjecturesForMathlib.Data.Nat.Full

/- Adapted from Formal Conjectures: selected declarations renamed as propositions.
The conditional lemmas below do not prove any open conjecture. -/
namespace ErdosCriteria
open Filter Real

noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

def OddGoal : Prop :=
    ∀ x : ℚ, x ∈ Set.Ioo 0 1 → Odd x.den →
      greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

def SquareGoal : Prop :=
    ∀ x : ℚ, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6) →
      greedyUnitFractionRem { n | IsSquare n } x =ᶠ[atTop] 0

def SeriesGoal : Prop :=
    Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ))

def SumOfRPowerful (r n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ r + 1 ∧ (∀ x ∈ s, Nat.Full r x) ∧ s.sum = n

def FullGoal : Prop := ∀ r ≥ 2, ∀ᶠ n in atTop, SumOfRPowerful r n



private theorem disprove {p : ℕ → Prop} (gap : ∀ N, ∃ t ≥ N, ¬ p t) :
    ¬ (∀ᶠ t in atTop, p t) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨t, ht, no⟩ := gap N
  exact no (hN t ht)

theorem refuteOdd (x : ℚ) (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (gap : ∀ N : ℕ, ∃ t ≥ N, greedyUnitFractionRem {n | Odd n} x t ≠ 0) :
    ¬ OddGoal := fun h => disprove (p := fun t => greedyUnitFractionRem {n | Odd n} x t = 0)
      gap (h x hx ho)

theorem refuteSquare (x : ℚ)
    (hx : (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6))
    (gap : ∀ N : ℕ, ∃ t ≥ N, greedyUnitFractionRem {n | IsSquare n} x t ≠ 0) :
    ¬ SquareGoal := fun h => disprove (p := fun t => greedyUnitFractionRem {n | IsSquare n} x t = 0)
      gap (h x hx)

theorem refuteFull (r : ℕ) (hr : 2 ≤ r)
    (gap : ∀ N : ℕ, ∃ n ≥ N, ¬ SumOfRPowerful r n) :
    ¬ FullGoal := fun h => disprove gap (h r hr)

theorem series_of_forms
    (forms : ∀ D : ℕ, 0 < D → ∃ u v : ℤ,
      let s := ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)
      0 < |u * s - v| ∧ (D : ℝ) * |u * s - v| < 1) : SeriesGoal := by
  rintro ⟨q, hq⟩
  obtain ⟨u,v,lo,hi⟩ := forms q.den q.den_pos
  rw [← hq] at lo hi
  have ident : (q.den : ℝ) * |(u : ℝ) * (q : ℝ) - v| =
      |((u * q.num - q.den * v : ℤ) : ℝ)| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den), ← abs_mul]
    congr 1
    push_cast
    have heq := congrArg (fun r : ℚ => (r : ℝ)) (Rat.den_mul_eq_num q)
    change (((q.den : ℚ) * q : ℚ) : ℝ) = ((q.num : ℚ) : ℝ) at heq
    push_cast at heq
    rw [mul_sub, mul_left_comm, heq]
  have pos := mul_pos (Nat.cast_pos.mpr q.den_pos : (0:ℝ) < q.den) lo
  rw [ident] at pos hi
  have h1 : 0 < |u * q.num - q.den * v| := by exact_mod_cast pos
  have h2 : |u * q.num - q.den * v| < 1 := by exact_mod_cast hi
  omega



/-- The rational witnesses may vary with the depth, but the finite set cannot. -/
theorem square_of_finite_survivors (F : Set ℚ) (hf : F.Finite)
    (valid : ∀ x ∈ F, (x : ℝ) ∈ Set.Ico 0 (π ^ 2 / 6 - 1) ∪ Set.Ico 1 (π ^ 2 / 6))
    (live : ∀ N : ℕ, ∃ t ≥ N, ∃ x ∈ F, greedyUnitFractionRem {n | IsSquare n} x t ≠ 0) :
    ¬ SquareGoal := by
  intro all
  have uniform : ∀ᶠ t in atTop, ∀ x ∈ F, greedyUnitFractionRem {n | IsSquare n} x t = 0 :=
    (eventually_all_finite hf).2 (fun x hx => all x (valid x hx))
  obtain ⟨N, hn⟩ := eventually_atTop.1 uniform
  obtain ⟨t, ht, x, hx, nonzero⟩ := live N
  exact nonzero (hn t ht x hx)

#print axioms refuteOdd
#print axioms refuteSquare
#print axioms refuteFull
#print axioms series_of_forms
#print axioms square_of_finite_survivors
end ErdosCriteria
