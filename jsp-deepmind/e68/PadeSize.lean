import Pade

namespace E68.Adjacent
open Nat Finset
set_option maxHeartbeats 1000000

theorem lin2 (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem p_lower (k d s : ℕ) : s^d ≤ p k d s := by
  unfold p
  apply le_trans _ (Finset.single_le_sum
    (f:=fun j => (k+d).choose (k+j) * (d+j).choose d * s^j)
    (fun j _ => Nat.zero_le _) (show d ∈ range (d+1) from mem_range.mpr (by omega)))
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (choose_pos le_rfl) (choose_pos (by omega)))

theorem p_upper {s : ℕ} (hs : 0 < s) (k d : ℕ) :
    p k d s ≤ 2^(k+4*d)*s^d := by
  calc
    _ ≤ ∑ _j ∈ range (d+1), 2^(k+d)*2^(2*d)*s^d := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
        ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))))
        (Nat.pow_le_pow_right hs (by omega))
    _ = (d+1)*(2^(k+d)*2^(2*d)*s^d) := by simp
    _ ≤ 2^d*(2^(k+d)*2^(2*d)*s^d) := Nat.mul_le_mul_right _ (lin2 d)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega

theorem rem_lower {k d : ℕ} (hk : d < k) (s : ℕ) :
    s^(k-1-d) ≤ rem k d s := by
  unfold rem
  apply le_trans _ (Finset.single_le_sum
    (f:=fun a => (k+d).choose a * (k-1-a).choose d * s^a)
    (fun j _ => Nat.zero_le _) (show k-1-d ∈ range k from mem_range.mpr (by omega)))
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (choose_pos (by omega)) (choose_pos (by omega)))

theorem rem_upper {s : ℕ} (hs : 0 < s) (k d : ℕ) :
    rem k d s ≤ 2^(3*k+d)*s^(k-1-d) := by
  calc
    _ ≤ ∑ _a ∈ range k, 2^(k+d)*2^k*s^(k-1-d) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := mem_range.mp ha
      by_cases h : d ≤ k-1-a
      · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
          ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))))
          (Nat.pow_le_pow_right hs (by omega))
      · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),mul_zero,zero_mul]
        exact Nat.zero_le _
    _ = k*(2^(k+d)*2^k*s^(k-1-d)) := by simp
    _ ≤ 2^k*(2^(k+d)*2^k*s^(k-1-d)) :=
      Nat.mul_le_mul_right _ ((Nat.le_succ k).trans (lin2 k))
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega

theorem rem_gap {k d s : ℕ} (hd : 1 ≤ d) (hk : 4*d ≤ k) (hk' : k < 4*d+8)
    (hs : 2^20 ≤ s) :
    2*p k d s < rem k d s ∧ rem k d s < s^k := by
  have hs' : 0 < s := by omega
  constructor
  · have hu : 2^(k+4*d+1) < s^(k-1-d-d) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hs (k-1-d-d))
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (p_upper hs' k d))
    apply lt_of_lt_of_le _ (rem_lower (by omega : d < k) s)
    rw [← mul_assoc, mul_comm 2, ← pow_succ, show s^(k-1-d) = s^(k-1-d-d)*s^d by
      rw [← pow_add,show k-1-d-d+d=k-1-d by omega]]
    exact Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos hs')
  · have hu : 2^(3*k+d) < s^(d+1) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hs (d+1))
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    apply lt_of_le_of_lt (rem_upper hs' k d)
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (n:=k-1-d) hs'))
    rw [← pow_add, show d+1+(k-1-d)=k by omega]

theorem approx {k d s : ℕ} (hod : Odd d) (hk : 4*d ≤ k) (hk' : k < 4*d+8)
    (hs : 2^20 ≤ s) :
    0 < q k d s ∧ q k d s < (p k d s:ℤ) ∧
    (p k d s:ℤ)*s^k - q k d s * ((s:ℤ)+1)^k = rem k d s := by
  have hd : 1 ≤ d := by obtain ⟨t,ht⟩ := hod; omega
  obtain ⟨hg,hr⟩ := rem_gap hd hk hk' hs
  have hp : 0 < p k d s := (Nat.pow_pos (by omega : 0 < s)).trans_le (p_lower _ _ _)
  have h := pade_identity k d s
  rw [hod.neg_one_pow,neg_one_mul] at h
  have he : (p k d s:ℤ)*(s:ℤ)^k - q k d s * ((s:ℤ)+1)^k = rem k d s := by linarith
  have hr' : (rem k d s:ℤ) < (p k d s:ℤ)*(s:ℤ)^k := by
    exact_mod_cast hr.trans_le (Nat.le_mul_of_pos_left _ hp)
  have hpos : 0 < q k d s := pos_of_mul_pos_left (by linarith only [h,hr'] :
      0 < q k d s * ((s:ℤ)+1)^k) (by positivity)
  refine ⟨hpos,?_,he⟩
  apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ ((s:ℤ)+1)^k by positivity)
  have hu : (p k d s:ℤ)*(s:ℤ)^k ≤ (p k d s:ℤ)*((s:ℤ)+1)^k := by gcongr; omega
  have hrpos : (0:ℤ) < rem k d s := by exact_mod_cast (by omega : 0 < rem k d s)
  linarith

#print axioms rem_gap
#print axioms approx
end E68.Adjacent
