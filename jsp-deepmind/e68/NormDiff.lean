import DiffBasis

namespace E68.Normalize
open Finset
set_option maxHeartbeats 870000

def D : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, n => f n
  | d+1, f, n => D d f n - D d f (n+1)

def good (f : ℕ → ℤ) := ∀ d n : ℕ, (d.factorial:ℤ) ∣ D d f n

theorem good_const (c : ℤ) : good (fun _ => c) := by
  have he (d n : ℕ) : D (d+1) (fun _ => c) n = 0 := by
    induction d generalizing n with
    | zero => simp [D]
    | succ d ih => rw [D,ih,ih,sub_zero]
  intro d n
  cases d with
  | zero => simp
  | succ d => rw [he];exact dvd_zero _

theorem D_linear (f g : ℕ → ℤ) (d n : ℕ) : D d (fun i => f i + g i) n = D d f n + D d g n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [D,ih,ih,D,D];ring

theorem good_add {f g : ℕ → ℤ} (hf : good f) (hg : good g) : good (fun i => f i+g i) := by
  intro d n
  rw [D_linear]
  exact dvd_add (hf _ _) (hg _ _)

theorem D_Mul (f : ℕ → ℤ) (a : ℤ) (d n : ℕ) :
    D (d+1) (fun i => (i-a)*f i) n =
      (n-a)*D (d+1) f n - ((d:ℤ)+1)*D d f (n+1) := by
  induction d generalizing n with
  | zero => simp [D];ring
  | succ d ih =>
    have h (t j : ℕ) : D (t+1) f j = D t f j - D t f (j+1) := rfl
    rw [D,ih,ih,h (d+1),h d (n+1)]
    push_cast;ring

theorem good_mul {f : ℕ → ℤ} (hf : good f) (a : ℤ) : good (fun i => (i-a)*f i) := by
  intro d n
  cases d with
  | zero => simp
  | succ d =>
    rw [D_Mul]
    apply dvd_sub (dvd_mul_of_dvd_right (hf _ _) _)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_dvd_mul_left _ (hf _ _)

def fall (l n : ℕ) : ℤ := n.descFactorial l

theorem good_fall_mul {f : ℕ → ℤ} (hf : good f) (l : ℕ) :
    good (fun n => fall l n*f n) := by
  induction l with
  | zero => simpa [fall] using hf
  | succ l ih =>
    have he : (fun n => fall (l+1) n*f n) = fun n : ℕ => ((n:ℤ)-l)*(fall l n*f n) := by
      funext n
      by_cases hl : l ≤ n
      · rw [fall,fall,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hl,mul_assoc]
      · simp [fall,Nat.descFactorial_of_lt (show n < l by omega)]
    rw [he];exact good_mul ih _

theorem good_power (k l : ℕ) : good (fun n => (fall l n)^k) := by
  induction k with
  | zero => simp only [pow_zero];exact good_const _
  | succ k ih => simp only [pow_succ'];exact good_fall_mul ih _

def short (k N n : ℕ) : ℤ := ∑ l ∈ range (N+1),(fall l n)^k
def Y (k n : ℕ) : ℤ := short k n n

theorem good_short (k N : ℕ) : good (short k N) := by
  induction N with
  | zero =>
    have he : short k 0 = fun n => fall 0 n ^ k := by funext n;simp [short]
    rw [he];exact good_power _ _
  | succ N ih =>
    have he : short k (N+1) = fun n => short k N n+(fall (N+1) n)^k :=
      funext (fun n => sum_range_succ _ _)
    rw [he];exact good_add ih (good_power _ _)

theorem short_eq {k N n : ℕ} (hk : 1 ≤ k) (hn : n ≤ N) : short k N n = Y k n := by
  symm;unfold Y short
  apply sum_subset (range_mono (by omega))
  intro i hi hh
  simp at hh
  rw [fall,Nat.descFactorial_of_lt (by omega),Nat.cast_zero,zero_pow (by omega)]

theorem local_D {f g : ℕ → ℤ} {d n : ℕ} (h : ∀ i, n ≤ i → i ≤ n+d → f i = g i) :
    D d f n = D d g n := by
  induction d generalizing n with
  | zero => exact h _ le_rfl le_rfl
  | succ d ih =>
    rw [D,D,ih (n:=n),ih (n:=n+1)] <;> exact fun i hi hj => h _ (by omega) (by omega)

theorem Y_dvd {k : ℕ} (hk : 1 ≤ k) : good (Y k) := by
  intro d n
  rw [local_D (g:=short k (n+d)) (fun i _ hi => (short_eq hk hi).symm)]
  exact good_short _ _ _ _

theorem Y_step (k n : ℕ) : Y k (n+1) = 1 + ((n:ℤ)+1)^k * Y k n := by
  rw [Y,short,sum_range_succ',Y,short,mul_sum,add_comm]
  simp only [fall,Nat.succ_descFactorial_succ,Nat.cast_mul,mul_pow,Nat.cast_add,
    Nat.cast_one,Nat.descFactorial_zero,one_pow]

#print axioms D_Mul
#print axioms Y_dvd
#print axioms Y_step
end E68.Normalize
