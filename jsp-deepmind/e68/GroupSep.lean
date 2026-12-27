import GroupHahn
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Choose.Factorization

namespace E68.Grouped
noncomputable section
set_option maxHeartbeats 1250000

theorem midval {p n : ℕ} (hp : Nat.Prime p) (hl : p ≤ n) (hu : n < 2*p) :
    n.factorial.factorization p = 1 := by
  induction n,hl using Nat.le_induction with
  | base =>
    have he := Nat.factorization_factorial_mul (n:=1) hp
    simpa using he
  | succ n hn ih =>
    have hnd : ¬ p ∣ n+1 := by
      intro h
      obtain ⟨a,ha⟩ := h
      rcases le_or_gt a 1 with h1|h1
      · nlinarith
      nlinarith
    rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,ih (by omega),zero_add]

theorem distinct_pow {i j a b : ℕ} (hi : 2 ≤ i) (hij : i < j) (hb : 0 < b) :
    i.factorial^a ≠ j.factorial^b := by
  obtain ⟨p,hp,hp1,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (j/2) (by omega)
  have hv := midval hp (by omega : p ≤ j) (by omega)
  intro he
  have hk := congrArg (fun x : ℕ => x.factorization p) he
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,hv,mul_one] at hk
  rcases lt_or_ge i p with hl|hl
  · rw [Nat.factorization_factorial_eq_zero_of_lt hl,mul_zero] at hk
    omega
  rw [midval hp hl (by omega),mul_one] at hk
  rw [hk] at he
  exact (Nat.pow_lt_pow_left (Nat.factorial_lt_of_lt (by omega) hij) hb.ne').ne he

def level (d : ℕ → ℕ) (i : ℕ) := Real.log (i.factorial:ℝ) / (d i : ℝ)

theorem lvl_pos {d : ℕ → ℕ} {i : ℕ} (hi : 2 ≤ i) (hd : 0 < d i) : 0 < level d i :=
  div_pos (Real.log_pos (by exact_mod_cast Nat.one_lt_factorial.mpr hi)) (by positivity)

theorem lvl_inj {d : ℕ → ℕ} {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hd : 0 < d i) (he : 0 < d j) (h : level d i = level d j) : i=j := by
  unfold level at h
  have ha := (div_eq_div_iff (by positivity : (d i:ℝ) ≠ 0)
    (by positivity : (d j:ℝ) ≠ 0)).mp h
  have hb : Real.log ((i.factorial:ℝ)^(d j)) = Real.log ((j.factorial:ℝ)^(d i)) := by
    rw [Real.log_pow,Real.log_pow]
    linarith
  have hc : i.factorial^(d j)=j.factorial^(d i) := by
    have hh := congrArg Real.exp hb
    rw [Real.exp_log (by positivity),Real.exp_log (by positivity)] at hh
    exact_mod_cast hh
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim (distinct_pow hi hl hd hc)
  · exact hl
  exact False.elim (distinct_pow hj hl he hc.symm)

#print axioms distinct_pow
#print axioms lvl_inj
end
end E68.Grouped
