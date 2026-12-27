import WedgeCell
import Mathlib.Tactic.Ring

namespace E68.Wedge
open Finset
set_option maxHeartbeats 600000

def fee (b c : ℕ) := (∑ j ∈ range b, (c-j)) + (∑ i ∈ range b, (i+1-c))

theorem front (b c : ℕ) (h : c≤b) : 2*(∑ j ∈ range b, (c-j))=c*(c+1) := by
  rw [←Nat.add_sub_of_le h,sum_range_add]
  simp only [show ∀ i, c-(c+i)=0 by intro i;omega, sum_const_zero,add_zero]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right]
    have ht := ih (by omega)
    rw [mul_add,ht,Nat.sub_zero]
    ring

theorem total (b c : ℕ) (h : c≤b) :
    2*fee b c = c*(c+1)+(b-c)*(b-c+1) := by
  rw [fee,mul_add,front _ _ h]
  congr 1
  induction b with
  | zero => have : c=0 := by omega
            simp [this]
  | succ b ih =>
    by_cases hh : c≤b
    · rw [sum_range_succ,mul_add,ih hh, Nat.succ_sub hh,Nat.succ_eq_add_one]
      ring
    · have : c=b+1 := by omega
      subst c
      have hz : ∑ i ∈ range (b+1), (i+1-(b+1)) = 0 := by
        exact sum_eq_zero fun i hi => by have := mem_range.mp hi;omega
      rw [hz];simp

theorem half (b : ℕ) : fee b (b/2)=(b+1)^2/4 := by
  have h := total b (b/2) (by omega)
  generalize hm : b/2=c at *
  rcases show b=2*c ∨ b=2*c+1 by omega with H|H <;> subst b
  · rw [show 2*c-c=c by omega] at h
    ring_nf at h ⊢
    omega
  · rw [show 2*c+1-c=c+1 by omega] at h
    ring_nf at h ⊢
    omega

#print axioms front
#print axioms total
#print axioms half
end E68.Wedge
