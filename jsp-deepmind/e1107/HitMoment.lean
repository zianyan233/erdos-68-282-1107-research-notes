import HitPair

/-! 不同指标只收一次权重；无共享且有单现指标的期望为零。 -/
namespace Erdos1107.Hit
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] {k : ℕ}

def lone (t : Fin k → ι) :=
  ∃ i ∈ useSet t, (univ.filter (fun j => t j=i)).card=1

theorem repeat_count {t : Fin k → ι} (ht : ¬ lone t) :
    k/2 ≤ k-(useSet t).card := by
  have h : 2*(useSet t).card≤k := by
    have hx : Set.MapsTo t (↑(univ : Finset (Fin k))) (↑(useSet t)) :=
      fun j _ => mem_image_of_mem t (mem_univ j)
    calc
      _ = ∑ _i ∈ useSet t, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ useSet t, (univ.filter (fun j => t j=i)).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨j,hj,hji⟩ := mem_image.mp hi
        have hp := card_pos.mpr (show (univ.filter (fun j => t j=i)).Nonempty from
          ⟨j,mem_filter.mpr ⟨hj,hji⟩⟩)
        have hn : (univ.filter (fun j => t j=i)).card≠1 := fun he => ht ⟨i,hi,he⟩
        omega
      _ = k := by rw [←card_eq_sum_card_fiberwise hx];simp
  omega

structure Data (ι : Type*) [DecidableEq ι] (k : ℕ) (p : ι → ℝ) (E : Finset (ι×ι))
    (u v d : ℝ) (A : (Fin k → ι) → ℝ) : Prop where
  pos : ∀ i, 0≤p i
  edges : ∀ e ∈ E, e.1≠e.2
  pu : 0≤u
  pv : 0≤v
  pd : 0≤d
  ud : d≤1
  vanish : ∀ t, ¬ linked E t → lone t → A t=0
  good : ∀ t, ¬ linked E t → |A t|≤u*d^(k-(useSet t).card)*bill p t
  bad : ∀ t, linked E t → |A t|≤v*bill p t

variable {p : ι → ℝ} {E : Finset (ι×ι)} {u v d : ℝ} {A : (Fin k → ι) → ℝ}

lemma Data.term (h : Data ι k p E u v d A) (t : Fin k → ι) :
    A t ≤ u*d^(k/2)*bill p t + v*∑ e ∈ E, charge p e t := by
  have hb := nonneg h.pos t
  have hr := mul_nonneg h.pv (sum_nonneg (fun e (_ : e∈E) => charge_pos h.pos e t))
  have hl := mul_nonneg (mul_nonneg h.pu (pow_nonneg h.pd (k/2))) hb
  by_cases he : linked E t
  · exact (le_abs_self _).trans ((h.bad _ he).trans ((mul_le_mul_of_nonneg_left
      (cover h.pos h.edges he) h.pv).trans (le_add_of_nonneg_left hl)))
  by_cases hs : lone t
  · rw [h.vanish _ he hs]
    exact add_nonneg hl hr
  have hp := pow_le_pow_of_le_one h.pd h.ud (repeat_count hs)
  exact (le_abs_self _).trans ((h.good _ he).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp h.pu) hb).trans (le_add_of_nonneg_right hr)))

variable [Fintype ι]

def budget (k : ℕ) (p : ι → ℝ) (E : Finset (ι×ι)) (u v d : ℝ) :=
  u*d^(k/2)*(1+k)^k + v*((∑ e ∈ E, edge p e)*(3+k)^k)

theorem Data.upper (h : Data ι k p E u v d A) (hp : ∑ i,p i≤1) :
    ∑ t,A t ≤ budget k p E u v d := by
  refine (sum_le_sum (fun t _ => h.term t)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (cost h.pos hp _)
      (mul_nonneg h.pu (pow_nonneg h.pd _)))
    (mul_le_mul_of_nonneg_left (edge_cost h.pos hp _ _) h.pv)

#print axioms repeat_count
#print axioms Data.term
#print axioms Data.upper
end
end Erdos1107.Hit
