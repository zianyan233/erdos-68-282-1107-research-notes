import LaneOriginal
namespace E68.Lane
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1550000

/-- AF4 的无除法形式，只用两条几何恒等式。 -/
theorem implicit_eq {K : Type} [CommRing K] (L w Y z x : K)
    (h1 : L*w = z*(1-L*x+L*x*Y)) (h2 : Y=z*(1-x+x*Y)) :
    Y=L*w+L*x*(Y-w)*(1-Y) := by
  linear_combination (x*Y+1-x)*(-h1)+(1-L*x+L*x*Y)*h2

def R (L : ℤ) : ℕ → Polynomial ℤ
  | 0 => C L*X
  | n+1 => C L * ∑ i : Fin (n+1),
      (R L i.val - if i.val=0 then X else 0) *
      ((if n-i.val=0 then 1 else 0) - R L (n-i.val))
termination_by n => n
decreasing_by all_goals omega

theorem hits {L : ℤ} {w : ℝ} (hw : L*w = 1) (n : ℕ) :
    plug w (R L n) = if n=0 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [R,map_mul];simp only [plug,coe_eval₂RingHom,eval₂_C,eval₂_X,Int.coe_castRingHom,hw,ite_true]
    | succ n =>
      rw [R,ite_eq_right (Nat.succ_ne_zero _),map_mul,map_sum]
      have hz (i : Fin (n+1)) : plug w ((if n-i.val=0 then 1 else 0)-R L (n-i.val)) = 0 := by
        rw [map_sub,ih _ (by omega)];split <;> simp
      simp only [map_mul,hz,mul_zero,sum_const_zero]

def shift (L : ℤ) (c : ℕ → ℤ) (h : ℕ) :=
  - ∑ i ∈ range (h+1), C (c i)*R L i
theorem cancel {L : ℤ} {w : ℝ} (hw : L*w = 1) (c : ℕ → ℤ) (h : ℕ) :
    plug w (shift L c h) + c 0 = 0 := by
  rw [shift,map_neg,map_sum,sum_eq_single 0]
  · rw [map_mul,hits hw];simp [plug]
  · intro i _ hi
    rw [map_mul,hits hw,ite_eq_right hi,mul_zero]
  · simp

#print axioms implicit_eq
#print axioms hits
#print axioms cancel
end
end E68.Lane
