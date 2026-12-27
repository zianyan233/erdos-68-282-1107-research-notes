import DiffBasis
import Mathlib.Data.Nat.Choose.Sum

/- H：用两次 Pascal 变换得到 Hermite 积分的离散恒等式。 -/
namespace E68.Adjacent
open Nat Finset
set_option maxHeartbeats 800000

def T (d h N : ℕ) : ℤ :=
  ∑ j ∈ range (h+1), (-1:ℤ)^j * N.choose j * (d+h-j).choose d

theorem T0 (d N : ℕ) : T d 0 N = 1 := by simp [T]
theorem Tinit (d h : ℕ) : T d h 0 = (d+h).choose d := by
  unfold T
  rw [sum_range_succ']
  simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]

theorem pascal (d h N : ℕ) : T d (h+1) (N+1) = T d (h+1) N - T d h N := by
  unfold T
  rw [sum_range_succ', sum_range_succ' _ (h+1)]
  have he : ∀ j, ((-1:ℤ)^(j+1) * (N+1).choose (j+1) * (d+(h+1)-(j+1)).choose d) =
      (-1:ℤ)^(j+1) * N.choose (j+1) * (d+(h+1)-(j+1)).choose d -
      (-1:ℤ)^j * N.choose j * (d+h-j).choose d := by
    intro j
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show d+(h+1)-(j+1)=d+h-j by omega]
    ring
  simp only [he, sum_sub_distrib, Nat.choose_zero_right]
  ring

theorem Tlow {N d : ℕ} (hn : N ≤ d) (h : ℕ) :
    T d h N = ((d+h-N).choose (d-N):ℤ) := by
  induction N generalizing h with
  | zero => simp [Tinit]
  | succ N ih =>
    cases h with
    | zero =>
      rw [T0]
      simp
    | succ h =>
      rw [pascal, ih (by omega), ih (by omega),
        show d+(h+1)-N=(d+h-N)+1 by omega, show d-N=d-(N+1)+1 by omega,
        Nat.choose_succ_succ, Nat.cast_add, show d+(h+1)-(N+1)=d+h-N by omega]
      ring

theorem Thigh (d h v : ℕ) : T d h (d+1+v) = (-1:ℤ)^h * v.choose h := by
  induction v generalizing h with
  | zero =>
    cases h with
    | zero => simp [T0]
    | succ h =>
      rw [add_zero, pascal, Tlow (le_refl d), Tlow (le_refl d)]
      simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ v ih =>
    cases h with
    | zero => simp [T0]
    | succ h =>
      rw [show d+1+v.succ=(d+1+v)+1 by omega,pascal,ih,ih,
        Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

def p (k d s : ℕ) : ℕ :=
  ∑ j ∈ range (d+1), (k+d).choose (k+j) * (d+j).choose d * s^j

def q (k d s : ℕ) : ℤ :=
  ∑ j ∈ range (d+1), (-1:ℤ)^j * (k+d).choose j * (d+d-j).choose d *
    ((s:ℤ)+1)^(d-j)

def rem (k d s : ℕ) : ℕ :=
  ∑ a ∈ range k, (k+d).choose a * (k-1-a).choose d * s^a

theorem cross (N j a : ℕ) (hj : j ≤ N) :
    N.choose j * (N-j).choose a = N.choose a * (N-a).choose j := by
  by_cases h : j+a ≤ N
  · have h1 := Nat.choose_mul (n:=N) (by omega : j ≤ j+a)
    have h2 := Nat.choose_mul (n:=N) (by omega : a ≤ j+a)
    rw [show j+a-j=a by omega] at h1
    rw [show j+a-a=j by omega] at h2
    rw [← h1,← h2,show (j+a).choose j = (j+a).choose a by
      simpa using Nat.choose_symm (show a ≤ j+a by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : N-j < a)]
    by_cases ha : a ≤ N
    · rw [Nat.choose_eq_zero_of_lt (by omega : N-a < j),mul_zero,mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge ha),zero_mul,mul_zero]

theorem expandPow (s n N : ℕ) (hn : n ≤ N) :
    ((s:ℤ)+1)^n = ∑ a ∈ range (N+1), (s:ℤ)^a * n.choose a := by
  rw [add_pow]
  simp only [one_pow,mul_one]
  apply sum_subset (range_mono (by omega))
  intro a _ ha
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at ha; omega : n < a)]
  simp

theorem transform (k d s : ℕ) :
    q k d s * ((s:ℤ)+1)^k =
      ∑ a ∈ range (k+d+1), ((k+d).choose a:ℤ) * T d d (k+d-a) * (s:ℤ)^a := by
  unfold q
  rw [sum_mul]
  have he : ∀ j ∈ range (d+1),
      (-1:ℤ)^j * (k+d).choose j * (d+d-j).choose d * ((s:ℤ)+1)^(d-j)*((s:ℤ)+1)^k =
      ∑ a ∈ range (k+d+1), ((k+d).choose a:ℤ) *
        ((-1:ℤ)^j * (k+d-a).choose j * (d+d-j).choose d) * (s:ℤ)^a := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [mul_assoc,← pow_add, show d-j+k=k+d-j by omega, expandPow s _ (k+d) (by omega), mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hx : ((k+d).choose j:ℤ) * (k+d-j).choose a =
        ((k+d).choose a:ℤ) * (k+d-a).choose j := by
      exact_mod_cast cross (k+d) j a (by omega)
    linear_combination ((-1:ℤ)^j * (d+d-j).choose d * (s:ℤ)^a) * hx
  rw [sum_congr rfl he, sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  unfold T
  rw [mul_sum, sum_mul]

theorem pade_identity (k d s : ℕ) :
    q k d s * ((s:ℤ)+1)^k =
      (-1:ℤ)^d * rem k d s + p k d s * (s:ℤ)^k := by
  rw [transform, show k+d+1=k+(d+1) by omega, sum_range_add]
  unfold rem p
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have ha' := mem_range.mp ha
    rw [show k+d-a=d+1+(k-1-a) by omega, Thigh]
    push_cast
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [Tlow (by omega : k+d-(k+j) ≤ d), show d+d-(k+d-(k+j))=d+j by omega,
      show d-(k+d-(k+j))=j by omega,show (d+j).choose j=(d+j).choose d by
        simpa using Nat.choose_symm (show d ≤ d+j by omega),pow_add]
    push_cast
    ring

#print axioms Tlow
#print axioms Thigh
#print axioms pade_identity
end E68.Adjacent
