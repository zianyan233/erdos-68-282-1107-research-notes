import RoundColumn

namespace E68.Squares
open E68.Stair Finset
noncomputable section
set_option maxHeartbeats 1350000

theorem before (n a : ℕ) :
    (∑ i ∈ range a, energy n (i+2)) ≤ (d (a+1):ℝ)/2 := by
  induction a with
  | zero => simp [d]
  | succ a ih =>
    rw [sum_range_succ]
    have hb : 2*(d (a+1):ℝ) ≤ d (a+2) := by
      by_cases ha : 2 ≤ a+1
      · exact d_twice ha
      have : a = 0 := by omega
      subst a; norm_num [d,Nat.factorial]
    linarith [energy_lo (n:=n) (by omega : 2 ≤ a+2)]

theorem after {n i : ℕ} (hi : 2 ≤ i) (a : ℕ) (hn : i+a ≤ n+1) :
    (∑ j ∈ range a, energy n (i+j)) ≤ 2*(n.factorial:ℝ)^2 / (d i:ℝ)^3 := by
  induction a generalizing i with
  | zero =>
    rw [sum_range_zero]
    positivity
  | succ a ih =>
    rw [sum_range_succ',add_zero]
    have he : (∑ j ∈ range a, energy n (i+(j+1))) =
        ∑ j ∈ range a, energy n (i+1+j) :=
      sum_congr rfl (fun j _ => by rw [show i+(j+1)=i+1+j by omega])
    rw [he]
    have hs := ih (by omega : 2 ≤ i+1) (by omega)
    have hu : 2*(n.factorial:ℝ)^2 / (d (i+1):ℝ)^3 ≤ (n.factorial:ℝ)^2 / (d i:ℝ)^3 := by
      have h0 := dr hi
      have h1 := dr (by omega : 2 ≤ i+1)
      field_simp
      nlinarith only [pow_le_pow_left₀ (by positivity) (d_twice hi) 3,show 0 ≤ (d i:ℝ)^3 by positivity]
    rw [mul_div_assoc,two_mul];exact add_le_add (hs.trans hu) (energy_hi hi (by omega))

theorem band {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    E n ≤ (d (k-1):ℝ)/2 + (d k:ℝ)/4 + (n.factorial:ℝ)^2/(d (k+1):ℝ)^3 +
      2*(n.factorial:ℝ)^2/(d (k+2):ℝ)^3 := by
  unfold E
  rw [show n-1=k+(n-1-k) by omega,sum_range_add]
  have hb : (∑ i ∈ range k, energy n (i+2)) ≤
      (d (k-1):ℝ)/2 + (d k:ℝ)/4 + (n.factorial:ℝ)^2/(d (k+1):ℝ)^3 := by
    conv => lhs;arg 1; arg 1; rw [show k=k-2+1+1 by omega]
    rw [sum_range_succ,sum_range_succ]
    rw [show k-2+2=k by omega,show k-2+1+2=k+1 by omega]
    have hu := before n (k-2)
    rw [show k-2+1=k-1 by omega] at hu
    exact add_le_add (add_le_add hu (energy_lo hk)) (energy_hi (by omega) (by omega))
  refine add_le_add hb ?_
  have he : (∑ j ∈ range (n-1-k), energy n (k+j+2)) =
      ∑ j ∈ range (n-1-k), energy n (k+2+j) :=
    sum_congr rfl (fun j _ => by rw [show k+j+2=k+2+j by omega])
  rw [he]
  exact after (by omega) _ (by omega)

theorem cutoff {n : ℕ} (hn : 4 ≤ n) :
    ∃ k, 2 ≤ k ∧ k < n ∧ (d k:ℝ) ≤ C n ∧ C n < d (k+1) ∧ n < 2*(k+1) := by
  have ha : (d 2:ℝ) ≤ C n := by
    have hp : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    norm_num [d,Nat.factorial]
    nlinarith only [hp,Csq n,Cpos n]
  have hb : C n < (d n:ℝ) := by
    have hl : (4:ℝ) ≤ n.factorial := by exact_mod_cast hn.trans (Nat.self_le_factorial _)
    rw [d_fact]
    nlinarith [Csq n]
  let P := fun k : ℕ => (d k:ℝ) ≤ C n
  let k := Nat.findGreatest P n
  have hk : 2 ≤ k := Nat.le_findGreatest (P:=P) (by omega) ha
  have hx : (d k:ℝ) ≤ C n := Nat.findGreatest_spec (P:=P) (by omega : 2 ≤ n) ha
  have hkn : k < n := lt_of_le_of_ne (Nat.findGreatest_le _) (by
    intro h;rw [h] at hx;linarith)
  have hy : C n < d (k+1) := lt_of_not_ge (Nat.findGreatest_is_greatest
    (P:=P) (by omega : k < k+1) hkn)
  refine ⟨k,hk,hkn,hx,hy,?_⟩
  by_contra hu
  have ht : (k+1).factorial * (k+1).factorial ≤ n.factorial := by
    apply le_trans _ (Nat.factorial_le (by omega : k+1+(k+1) ≤ n))
    rw [←Nat.add_choose_mul_factorial_mul_factorial (k+1) (k+1),Nat.mul_assoc]
    have hh := Nat.choose_pos (by omega : k+1 ≤ k+1+(k+1))
    exact le_mul_of_one_le_left (Nat.zero_le _) hh
  have hl : ((k+1).factorial:ℝ) * (k+1).factorial ≤ n.factorial := by exact_mod_cast ht
  rw [d_fact] at hy
  nlinarith [Csq n,Cpos n,Nat.cast_nonneg (α:=ℝ) n.factorial]

#print axioms before
#print axioms after
#print axioms band
#print axioms cutoff
end
end E68.Squares
