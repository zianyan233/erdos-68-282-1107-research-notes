import OrbitStop

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair
set_option maxHeartbeats 1000000

def paidQ (n : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | t+1, x => paidQ n t x + walk n t x / d (n+t)

def credit (n t : ℕ) (x : ℤ) :=
  (↑(n+t:ℕ)+1:ℤ)*walk n t x + (↑(n+t:ℕ):ℤ)*d (n+t)*paidQ n t x

def denQ (i : ℕ) : ℤ := ((i:ℤ)+1)*d i
def bonus (i : ℕ) : ℤ := d i + (i:ℤ)*(i+1)

theorem d_next {i : ℕ} (_hi : 2 ≤ i) :
    (d (i+1):ℤ) = ((i:ℤ)+1)*d i + i := by
  have he : d i+1 = i.factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
  have he' : d (i+1)+1 = (i+1)*i.factorial := by
    rw [← Nat.factorial_succ]; exact Nat.sub_add_cancel (Nat.factorial_pos _)
  have hh : d (i+1) = (i+1)*d i + i := by rw [← he] at he';nlinarith
  exact_mod_cast hh

theorem advance_quot (i : ℕ) (x : ℤ) :
    advance i x = ((i:ℤ)+1)*x-i*d i*(x / d i) := by
  have he := Int.emod_add_mul_ediv x (d i)
  rw [advance]
  linear_combination (i:ℤ)*he

theorem credit_step {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (x : ℤ) :
    credit n (t+1) x = (↑(n+t:ℕ)+2:ℤ)*credit n t x + bonus (n+t)*paidQ n (t+1) x := by
  rw [credit,credit,bonus,paidQ,walk,Function.comp_apply,advance_quot,
    show n+(t+1)=n+t+1 by omega,d_next (by omega),Nat.cast_add (n+t) 1,Nat.cast_one]
  ring

theorem den_pos {i : ℕ} (hi : 2 ≤ i) : 0 < denQ i := by
  have hp := dpos hi
  unfold denQ; positivity

def level (n t : ℕ) (x : ℤ) := credit n t x + d (n+t)*paidQ n t x

theorem exact_split (n t : ℕ) (x : ℤ) :
    level n t x = denQ (n+t)*paidQ n (t+1) x +
      ((↑(n+t:ℕ):ℤ)+1)*(walk n t x % d (n+t)) := by
  have he := Int.emod_add_mul_ediv (walk n t x) (d (n+t))
  rw [level,credit,denQ,paidQ]
  linear_combination -((↑(n+t:ℕ):ℤ)+1)*he

theorem lower_upper {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (x : ℤ) :
    denQ (n+t)*paidQ n (t+1) x ≤ level n t x ∧
    level n t x < denQ (n+t)*(paidQ n (t+1) x+1) := by
  have hd : 0 < (d (n+t):ℤ) := by exact_mod_cast dpos (by omega : 2 ≤ n+t)
  rw [exact_split, mul_add (denQ _) _ 1,mul_one]
  have hp : 0 < ((↑(n+t:ℕ):ℤ)+1) := by positivity
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le (Int.emod_nonneg _ hd.ne')),
    add_lt_add_right (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ hd) hp) _⟩

theorem monotone_pair {n : ℕ} (hn : 2 ≤ n) {x y : ℤ} (hxy : x ≤ y) (t : ℕ) :
    paidQ n t x ≤ paidQ n t y ∧
    ((n+t+1).factorial:ℤ)*(y-x) ≤ n.factorial*(credit n t y-credit n t x) := by
  induction t with
  | zero =>
    simp only [paidQ,credit,walk,id_eq,add_zero,mul_zero,le_refl,true_and,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  | succ t ih =>
    have hp : 0 < (n.factorial:ℤ) := by exact_mod_cast Nat.factorial_pos _
    have hc : credit n t x ≤ credit n t y := sub_nonneg.mp
      (nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) (sub_nonneg.mpr hxy)).trans ih.2) hp)
    have hl : level n t x ≤ level n t y := add_le_add hc
      (mul_le_mul_of_nonneg_left ih.1 (by positivity))
    have hu : paidQ n (t+1) x ≤ paidQ n (t+1) y := by
      have hh := ((lower_upper hn t x).1.trans hl).trans_lt (lower_upper hn t y).2
      exact Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left hh (den_pos (by omega)).le)
    refine ⟨hu,?_⟩
    rw [credit_step hn,credit_step hn,show n+(t+1)=n+t+1 by omega,
      Nat.factorial_succ (n+t+1),Nat.cast_mul,Nat.cast_add (n+t+1) 1,Nat.cast_add (n+t) 1,
      Nat.cast_one]
    have hb : 0 ≤ bonus (n+t) := by unfold bonus; positivity
    have h1 := mul_le_mul_of_nonneg_left ih.2 (by positivity : (0:ℤ) ≤ ↑(n+t:ℕ)+2)
    have h2 := mul_le_mul_of_nonneg_left hu (mul_nonneg hp.le hb)
    linarith only [h1,h2]

#print axioms credit_step
#print axioms lower_upper
#print axioms monotone_pair
end E68.Orbit
