import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
/-! AV-T：r 张表可各自不同；每个低项只要求缺少某一坐标。 -/
namespace Erdos1107.Array
open Finset Function
variable {I R X J : Type*} [DecidableEq I] [CommRing R]

def delta (z : I → X) (i : I) (f : (I → X) → R) (x : I → X) :=
  f (update x i (z i)) - f x

def diff (z : I → X) : List I → ((I → X) → R) → (I → X) → R
  | [], f => f
  | i::s, f => diff z s (delta z i f)

lemma drop (z : I → X) (s : List I) (x : I → X)
    {f : (I → X) → R} {a : I} (ha : a ∈ s)
    (h : ∀ y b, f (update y a b) = f y) : diff z s f x = 0 := by
  induction s generalizing f with
  | nil => simp at ha
  | cons i s ih =>
    rw [diff]
    by_cases he : a=i
    · subst i
      have hz : delta z a f = fun _ => 0 := by funext y; simp [delta,h]
      rw [hz]
      clear ih ha
      induction s with
      | nil => rfl
      | cons j t it =>
        rw [diff,show delta z j (fun _ => (0:R)) = fun _ => 0 by funext y; simp [delta]]
        exact it
    apply ih (List.mem_cons.mp ha |>.resolve_left he)
    intro y b
    simp only [delta,update_comm he,h]

lemma full (z x : I → X) (s : List I) (hn : s.Nodup) (H : I → X → R) (b : R) :
    diff z s (fun y=>b*∏ i∈s.toFinset,H i (y i)) x =
      b*∏ i∈s.toFinset,(H i (z i)-H i (x i)) := by
  induction s generalizing b with
  | nil => simp [diff]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    have hif : i ∉ s.toFinset := by simpa using hi
    rw [diff]
    have eq : delta z i (fun y => b*∏ j∈(i::s).toFinset, H j (y j)) =
        fun y => b * (H i (z i)-H i (y i)) * ∏ j∈s.toFinset, H j (y j) := by
      funext y
      have e : (∏ j∈s.toFinset, H j (update y i (z i) j)) =
          ∏ j∈s.toFinset, H j (y j) := by
        refine prod_congr rfl fun j hj => ?_
        rw [update_of_ne (ne_of_mem_of_not_mem hj hif)]
      simp only [delta,List.toFinset_cons,prod_insert hif,update_self,e]
      ring
    rw [eq]
    have base {u : List I} (hu : i ∉ u) (f : (I → X) → R) :
        diff z u (fun y => (H i (z i)-H i (y i))*f y) x =
          (H i (z i)-H i (x i))*diff z u f x := by
      induction u generalizing f with
      | nil => rfl
      | cons j t it =>
        have hij : i ≠ j := by intro he; exact hu (List.mem_cons.mpr (.inl he))
        have ht : i ∉ t := fun h => hu (List.mem_cons.mpr (.inr h))
        rw [diff,diff,←it ht]
        congr 1
        funext y
        simp only [delta,update_of_ne hij,mul_sub]
    simp_rw [show ∀ y : I → X,
        b*(H i (z i)-H i (y i))*(∏ j∈s.toFinset,H j (y j)) =
        (H i (z i)-H i (y i))*(b*∏ j∈s.toFinset,H j (y j)) from fun y => by ring]
    rw [base hi,ih hs,List.toFinset_cons,prod_insert hif]
    ring

lemma add_sum (z x : I → X) (s : List I) (T : Finset J) (f : (I → X) → R)
    (F : J → (I → X) → R) : diff z s (fun y=> f y + ∑ j∈T,F j y) x =
      diff z s f x + ∑ j∈T,diff z s (F j) x := by
  induction s generalizing f F with
  | nil => rfl
  | cons i s ih =>
    have e : delta z i (fun y=>f y+∑ j∈T,F j y) =
        fun y => delta z i f y + ∑ j∈T, delta z i (F j) y := by
      funext y; simp only [delta,sum_sub_distrib]; ring
    simp only [diff,e]
    exact ih _ _

theorem array (z x : I → X) (s : List I) (hn : s.Nodup) (H : I → X → R) (b : R)
    (T : Finset J) (F : J → (I → X) → R)
    (h : ∀ j∈T, ∃ i∈s, ∀ y a, F j (update y i a) = F j y) :
    diff z s (fun y=> b*(∏ i∈s.toFinset,H i (y i)) + ∑ j∈T,F j y) x =
      b*∏ i∈s.toFinset,(H i (z i)-H i (x i)) := by
  rw [add_sum,full z x s hn]
  have he : ∑ j∈T,diff z s (F j) x = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨i,hi,hf⟩ := h j hj
    exact drop z s x hi hf
  rw [he,add_zero]

#print axioms drop
#print axioms full
#print axioms array
end Erdos1107.Array
