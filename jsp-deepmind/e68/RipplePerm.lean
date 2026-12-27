import RippleDither
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
namespace E68.Ripple
open Finset
noncomputable section
set_option maxHeartbeats 900000

variable {K R : ℕ}

def flip (u : Tape K R) : Tape K R :=
  fun i => if i = 0 then u 0 else u 0 - u i
def wave (n x : ℕ) (u : Tape K R) : Tape K R := flip (tune n x u)

theorem flip_twice (u : Tape K R) : flip (flip u) = u := by
  funext i
  by_cases h : i=0 <;> simp [flip,h]

theorem wave_bijective [NeZero R] (n x : ℕ) :
    Function.Bijective (wave (K:=K) (R:=R) n x) := by
  apply Function.Injective.bijective_of_finite
  intro u v h
  have ht : tune n x u = tune n x v := by
    rw [wave,wave] at h
    rw [← flip_twice (tune n x u), h, flip_twice]
  by_contra hu
  let s := univ.filter fun i => u i ≠ v i
  have hs : s.Nonempty := by
    have : ∃ i, u i ≠ v i := Function.ne_iff.mp hu
    obtain ⟨i,hi⟩ := this
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image s Fin.val hs
  have he : pref n x u i = pref n x v i := by
    unfold pref
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases hj : i.val < j.val
    · have ha : u j = v j := by
        by_contra hne
        exact hj.not_ge (hmax j (mem_filter.mpr ⟨mem_univ _,hne⟩))
      rw [ha]
    · simp [hj]
  have heq := congrFun ht i
  simp only [tune,he,add_left_inj] at heq
  exact (mem_filter.mp hi).2 heq

#print axioms wave_bijective
end
end E68.Ripple
