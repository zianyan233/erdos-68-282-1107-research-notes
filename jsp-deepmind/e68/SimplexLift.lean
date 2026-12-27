import SimplexPick
import Mathlib.Algebra.Ring.GeomSum
namespace E68.Simplex
open Finset Polynomial
noncomputable section

variable {L H h n : ℕ} {ι : Type} (s : Finset ι) (a : ι → Term L)

def rays (L : ℕ) : R := (∑ i ∈ range L, X^i) * X

theorem ray_pow (L j : ℕ) :
    (X : R)^(L+1) ∣ X^j - ((1-X)*rays L)^j := by
  apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
  have e : (1-X : R)*rays L = (1-X^L)*X := by
    rw [rays,←mul_assoc,mul_comm (1-X),geom_sum_mul_neg]
  rw [e,sub_mul,one_mul,sub_sub_cancel,←pow_succ]

def rawTerm (u : Term L) (A : Slice L) : R :=
  if u.B ⊆ A then C (u.c * (A.card:ℚ)^u.j) * X^u.w * (rays L)^u.j else 0

theorem lift_term (u : Term L) (A : Slice L) (hu : u.j ≤ H) :
    (X : R)^(L+1) ∣ part H u A - (1-X)^H * rawTerm u A := by
  rw [part,rawTerm]
  split
  next =>
    let T : R := C (u.c * (A.card:ℚ)^u.j) * (1-X)^(H-u.j) * X^u.w
    convert dvd_mul_of_dvd_right (ray_pow L u.j) T using 1
    rw [kernel,pow_add,mul_pow]
    dsimp [T]
    have e : (1-X : R)^H = (1-X)^(H-u.j)*(1-X)^u.j := by
      rw [← pow_add,Nat.sub_add_cancel hu]
    rw [e]
    ring
  next => simp

def raw (A : Slice L) : R := ∑ i ∈ s, rawTerm (a i) A

theorem lift_sum (A : Slice L) (hH : ∀ i ∈ s, (a i).j ≤ H)
    (hz : (X:R)^(L+1) ∣ raw s a A) : (X:R)^(L+1) ∣ probe s a H A := by
  have hd : (X:R)^(L+1) ∣ probe s a H A - (1-X)^H * raw s a A := by
    rw [probe,raw,mul_sum,←sum_sub_distrib]
    exact dvd_sum fun i hi => lift_term _ _ (hH i hi)
  have hp : (X:R)^(L+1) ∣ (1-X)^H * raw s a A := dvd_mul_of_dvd_right hz _
  exact (dvd_sub_left hp).mp hd

theorem raw_detect (ha : ∀ i ∈ s, (a i).w + h ≤ L)
    (hmain : (∑ i ∈ s, core h (a i)) ≠ 0) :
    ∃ A n, n ≤ L ∧ (raw s a A).coeff n ≠ 0 := by
  classical
  let B := s.sup (fun i => (a i).j)
  obtain ⟨A,t,ht,he⟩ := detect s a (Nat.le_add_right h B) ha hmain
  by_contra! hn
  apply he
  have hH : ∀ i ∈ s, (a i).j ≤ h+B := by
    intro i hi
    exact (Finset.le_sup (f:=fun i => (a i).j) hi).trans (Nat.le_add_left ..)
  have hd : (X:R)^(L+1) ∣ raw s a A :=
    X_pow_dvd_iff.mpr fun k hk => hn A k (Nat.le_of_lt_succ hk)
  exact X_pow_dvd_iff.mp (lift_sum s a A hH hd) t (by omega)

#print axioms ray_pow
#print axioms raw_detect
end
end E68.Simplex
