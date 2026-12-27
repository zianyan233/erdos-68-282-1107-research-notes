import SimplexSlice
import Mathlib.RingTheory.Coprime.Lemmas
namespace E68.Simplex
open Finset Polynomial
noncomputable section

variable {L H h n : ℕ} {ι : Type} (s : Finset ι) (a : ι → Term L)

def face (h : ℕ) (u : Term L) : R :=
  if u.j ≤ h then C (u.c * (share u.B).coeff (h-u.j)) * kernel h u else 0

theorem transport (u : Term L) (hh : h ≤ H) :
    (aux H n u).coeff h = ((1-X : R)^(H-h)*face h u).coeff n := by
  rw [aux,coeff_C_mul,coeff_mul_X_pow',face]
  split
  next h₁ =>
    have e : (1-X : R)^(H-h) * kernel h u = kernel H u := by
      rw [kernel,kernel,←mul_assoc,←pow_add,show H-h+(h-u.j)=H-u.j by omega]
    rw [mul_left_comm _ (C _),e,coeff_C_mul]
    ring
  next => simp

theorem face_bound (u : Term L) (hu : u.w + h ≤ L) : (face h u).natDegree ≤ L := by
  rw [face]
  split
  next hj =>
    have e : natDegree (1-X : R) ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,kernel]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_X_pow]
    have ht := Nat.mul_le_mul_left (h-u.j) e
    rw [mul_one] at ht
    omega
  next => simp

def core (h : ℕ) (u : Term L) : ℚ := if u.j=h ∧ u.B=∅ then u.c else 0

theorem face_one (u : Term L) : (face h u).eval 1 = core h u := by
  by_cases hj : u.j = h
  · simp [face,kernel,hj,share_zero,core]
  · rw [core,ite_eq_right (fun e => hj e.1),face]
    split
    next ha =>
      have hn : h-u.j ≠ 0 := by omega
      simp [kernel,zero_pow hn]
    next => simp

theorem face_vanish (hh : h ≤ H) (ha : ∀ i ∈ s, (a i).w + h ≤ L)
    (hz : ∀ A n, n ≤ L → (probe s a H A).coeff n = 0) :
    ∑ i ∈ s, face h (a i) = 0 := by
  have e : (X : R) ^ (L+1) ∣ (1-X : R)^(H-h) * ∑ i ∈ s, face h (a i) := by
    apply X_pow_dvd_iff.mpr
    intro t ht
    rw [mul_sum,finsetSum_coeff]
    simp_rw [← transport _ hh]
    rw [← finsetSum_coeff,aux_zero s a (Nat.le_of_lt_succ ht) (fun A => hz A t (by omega)),coeff_zero]
  have c : IsCoprime (X : R) (1-X) := ⟨1,1,by ring⟩
  have d : (X : R)^(L+1) ∣ ∑ i ∈ s, face h (a i) := c.pow.dvd_of_dvd_mul_left e
  by_contra hne
  have ub : natDegree (∑ i ∈ s, face h (a i)) ≤ L :=
    natDegree_sum_le_of_forall_le s _ (fun i hi => face_bound _ (ha i hi))
  have he := (natDegree_le_of_dvd d hne).trans ub
  rw [natDegree_X_pow] at he
  omega

theorem detect (hh : h ≤ H) (ha : ∀ i ∈ s, (a i).w + h ≤ L)
    (hmain : (∑ i ∈ s, core h (a i)) ≠ 0) :
    ∃ A n, n ≤ L ∧ (probe s a H A).coeff n ≠ 0 := by
  by_contra! hz
  apply hmain
  simp_rw [← face_one]
  rw [← eval_finsetSum,face_vanish s a hh ha hz,eval_zero]

#print axioms transport
#print axioms face_vanish
#print axioms detect
end
end E68.Simplex
