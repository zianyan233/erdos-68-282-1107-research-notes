import SlideBound
namespace E68.Slide
open E68.Coupled
noncomputable section
set_option maxHeartbeats 1200000

def reserve (D L A : ℕ) := (D*A+2)^(L/(D-L)+1)

theorem space {D L : ℕ} (h : L < D) (A : ℕ) :
    (D*(reserve D L A*A)+1)^L < (reserve D L A+1)^D := by
  let R := D*A+2
  have hR : 1 < R := by unfold R;omega
  let H := reserve D L A
  have hH : 0 < H := pow_pos (by omega : 0 < R) _
  have he : R^L < H^(D-L) := by
    unfold H reserve
    rw [←pow_mul]
    exact pow_lt_pow_right₀ hR ((Nat.div_lt_iff_lt_mul (by omega : 0 < D-L)).mp
      (Nat.lt_succ_self _))
  have h1 : D*(H*A)+1 ≤ R*H := by
    unfold R
    rw [add_mul,mul_right_comm D A,mul_assoc D H]
    omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_left h1 L)
  rw [mul_pow]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right he (pow_pos hH L))
  rw [←pow_add,Nat.sub_add_cancel h.le]
  exact Nat.pow_le_pow_left (Nat.le_succ H) _

def cap (K n r L : ℕ) := reserve (dim K*(r+1)) L (alphabet K n L)

theorem cap_room {K n r L : ℕ} (h : L < dim K*(r+1)) :
    room K n r L (cap K n r L) := space h _

theorem alphabet_log (K n L : ℕ) :
    Real.log (alphabet K n L) ≤ (Real.log 4+4)*((n:ℝ)+L) +
      ((n:ℝ)*Real.log K + (L:ℝ)*Real.log (2*K)) := by
  by_cases hK : K = 0
  · subst K
    by_cases hh : n + L = 0
    · have : n=0 := by omega
      have : L=0 := by omega
      subst n L
      simp [alphabet,Nat.lcmUpto]
    have hv : (0:ℕ)^n*(2*0)^L = 0 := by rw [mul_zero,←pow_add,zero_pow hh]
    rw [alphabet,hv,mul_zero,Nat.cast_zero,Real.log_zero,mul_zero,mul_zero,Real.log_zero]
    simp only [mul_zero,add_zero]
    positivity
  have hu := Nat.lcmUpto_pos (n+L)
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (n+L))
  rw [Chebyshev.psi_eq_log_lcmUpto,Nat.cast_add] at h1
  rw [alphabet,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow]
  exact add_le_add_left h1 _

#print axioms space
#print axioms cap_room
#print axioms alphabet_log
end
end E68.Slide
