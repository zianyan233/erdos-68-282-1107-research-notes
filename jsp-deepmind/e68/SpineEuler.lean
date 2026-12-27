import SpineLeibniz
namespace E68.Spine
open Polynomial Function
noncomputable section
set_option maxHeartbeats 1350000
variable {R : Type} [CommRing R]

def eul (f : R[X]) := X*derivative f
def expo (f : R[X]) := eul f + X*f
theorem eul_at (f : R[X]) (n : ℕ) : (eul f).coeff n=f.coeff n*(n:R) := by
  cases n with
  | zero => simp [eul]
  | succ n => rw [eul,coeff_X_mul,coeff_derivative];simp

theorem eul_iter (f : R[X]) (i n : ℕ) :
    (eul^[i] f).coeff n=f.coeff n*(n:R)^i := by
  induction i with
  | zero => rw [iterate_zero_apply,pow_zero,mul_one]
  | succ i ih => rw [iterate_succ_apply',eul_at,ih,pow_succ,mul_assoc]

theorem eul_char {p : ℕ} [Fact p.Prime] [CharP R p] (f : R[X]) :
    curv p eul f=0 := by
  have hc : ∀ n : ℕ, (n:R)^p=(n:R) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero,zero_pow (Fact.out : p.Prime).ne_zero]
    | succ n ih => rw [Nat.cast_succ,add_pow_char _ _ p,ih,one_pow]
  rw [curv,sub_eq_zero]
  ext n
  rw [eul_iter,eul_at,hc]

theorem exp_powers (n : ℕ) :
    (expo^[n] (1:R[X])).coeff n=1 ∧
      ∀ k>n, (expo^[n] (1:R[X])).coeff k=0 := by
  induction n with
  | zero =>
    constructor
    · simp
    · intro k hk;simp [coeff_one,ne_of_gt hk]
  | succ n ih =>
    rw [iterate_succ_apply',expo,coeff_add,eul_at,coeff_X_mul,ih.2 _ (by omega),ih.1]
    refine ⟨by simp,?_⟩
    rintro (_|k) hk
    · omega
    rw [coeff_add,eul_at,coeff_X_mul,ih.2 _ (by omega),ih.2 k (by omega),zero_mul,zero_add]

theorem exp_curv {p : ℕ} (hp : 2≤p) : (curv p expo (1:R[X])).coeff p=1 := by
  rw [curv,coeff_sub,(exp_powers p).1]
  have h : (expo (1:R[X])).coeff p = 0 := (exp_powers 1).2 _ hp
  rw [h,sub_zero]

theorem exp_neq [Nontrivial R] {p : ℕ} (hp : p.Prime) : curv p expo (1:R[X]) ≠ 0 := by
  intro he
  have h : (curv p expo (1:R[X])).coeff p=1 := exp_curv hp.two_le
  rw [he,coeff_zero] at h
  exact zero_ne_one h
end
#print axioms eul_char
#print axioms exp_curv
#print axioms exp_neq
end E68.Spine
