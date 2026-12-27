import PadeSize
namespace E68.Adjacent
open Nat E68.Differences
noncomputable section
set_option maxHeartbeats 1000000

theorem propagate {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (↑(i+1:ℕ):ℝ)^k * r k i = 1 + r k (i+1) := by
  rw [r_eq hk, layer_step hk, r_eq hk, factorial_succ, Nat.cast_mul, mul_pow]
  field_simp

def delta (k d i : ℕ) : ℝ :=
  (p k d (i+1):ℝ)*r k (i+1) - (q k d (i+1):ℝ)*r k i

def weight (k d i : ℕ) : ℤ :=
  (p k d (i+1):ℤ)*(i+1).factorial^k - q k d (i+1)*i.factorial^k

theorem weight_cut {k m i : ℕ} (hk : 1 ≤ k) (hi : m ≤ i) (d : ℕ) :
    ∃ z : ℤ, (weight k d i:ℝ) * layer k m = z + delta k d i := by
  obtain ⟨a,ha⟩ := integer_cut hk hi
  obtain ⟨b,hb⟩ := integer_cut hk (by omega : m ≤ i+1)
  refine ⟨(p k d (i+1):ℤ)*b - q k d (i+1)*a,?_⟩
  unfold weight delta
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  rw [sub_mul,mul_assoc,mul_assoc _ _ (layer k m),hb,ha]
  ring

theorem relation {k d : ℕ} (hk : 1 ≤ k) (hd : Odd d) (i : ℕ) :
    (↑(i+1:ℕ):ℝ)^k * delta k d i =
    (rem k d (i+1):ℝ)*r k (i+1) - (q k d (i+1):ℝ) * (r k (i+1) - r k (i+2)) := by
  have hu := pade_identity k d (i+1)
  rw [hd.neg_one_pow,neg_one_mul] at hu
  have he : (p k d (i+1):ℝ) * (↑(i+1:ℕ):ℝ)^k =
      (rem k d (i+1):ℝ) + q k d (i+1) * (↑(i+2:ℕ):ℝ)^k := by
    have hu' : (p k d (i+1):ℤ) * (↑(i+1:ℕ):ℤ)^k =
        (rem k d (i+1):ℤ) + q k d (i+1) * (↑(i+2:ℕ):ℤ)^k := by
      rw [show (↑(i+2:ℕ):ℤ)=↑(i+1:ℕ)+1 by omega]
      linarith only [hu]
    exact_mod_cast hu'
  unfold delta
  linear_combination (r k (i+1))*he + (q k d (i+1):ℝ) * propagate hk (i+1) -
    (q k d (i+1):ℝ) * propagate hk i

theorem sign {k d i : ℕ} (hd : Odd d) (hk : 4*d ≤ k) (hk' : k < 4*d+8)
    (hi : 2^20 ≤ i+1) : 0 < delta k d i ∧
      (↑(i+1:ℕ):ℝ)^(d+1) * (↑(i+2:ℕ):ℝ)^k * delta k d i ≤ (2:ℝ)^(3*k+d+1) := by
  have hd' : 1 ≤ d := by obtain ⟨t,ht⟩ := hd; omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hq,hqp,_⟩ := approx hd hk hk' hi
  have hg := (rem_gap hd' hk hk' hi).1
  have hq' : 0 < (q k d (i+1):ℝ) := by exact_mod_cast hq
  have hqr : (q k d (i+1):ℝ) < (rem k d (i+1):ℝ) := by
    exact_mod_cast (by omega : q k d (i+1) < (rem k d (i+1):ℤ))
  have hx : 0 < r k (i+1) := r_posdif hk1 0 _
  have hy : 0 < r k (i+2) := r_posdif hk1 0 _
  have hz : 0 < r k (i+1) - r k (i+2) := r_posdif hk1 1 _
  have hrel := relation hk1 hd i
  have hp : 0 < (↑(i+1:ℕ):ℝ)^k := by positivity
  constructor
  · apply pos_of_mul_pos_right _ hp.le
    rw [hrel]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left (sub_lt_self _ hy) hq' |>.trans
      (mul_lt_mul_of_pos_right hqr hx))
  · have h1 : (↑(i+2:ℕ):ℝ)^k * r k (i+1) ≤ 2 := by
      apply le_trans (mul_le_mul_of_nonneg_left (r_bound hk1 (i+1)) (by positivity))
      rw [show (↑(i+2:ℕ):ℝ)=↑(i+1:ℕ)+1 by push_cast; ring]
      rw [div_pow, one_pow]
      field_simp
      exact le_rfl
    have h2 : (rem k d (i+1):ℝ) ≤ (2:ℝ)^(3*k+d)*(↑(i+1:ℕ):ℝ)^(k-1-d) := by
      exact_mod_cast rem_upper (Nat.succ_pos i) k d
    have h3 : (↑(i+1:ℕ):ℝ)^k * delta k d i ≤ (rem k d (i+1):ℝ)*r k (i+1) := by
      rw [hrel]
      exact sub_le_self _ (mul_pos hq' hz).le
    let X := (↑(i+1:ℕ):ℝ)
    let Y := (↑(i+2:ℕ):ℝ)
    have h4 := h3.trans (mul_le_mul_of_nonneg_right h2 hx.le)
    have hp' : 0 < X := by unfold X; positivity
    have hp'' : 0 < Y := by unfold Y; positivity
    have ht := mul_le_mul_of_nonneg_left h4 (show 0 ≤ X^(d+1)*Y^k by positivity)
    apply le_of_mul_le_mul_left _ hp
    change X^k * (X^(d+1)*Y^k*delta k d i) ≤ X^k * 2^(3*k+d+1)
    calc
      _ = (X^(d+1)*Y^k) * (X^k * delta k d i) := by ring
      _ ≤ _ := ht
      _ = X^k * 2^(3*k+d) * (Y^k * r k (i+1)) := by
        change X^(d+1)*Y^k*(2^(3*k+d)*X^(k-1-d)*r k (i+1)) = _
        rw [show X^(d+1)*Y^k*(2^(3*k+d)*X^(k-1-d)*r k (i+1)) =
            X^(d+1)*X^(k-1-d)*2^(3*k+d)*(Y^k*r k (i+1)) by ring, ← pow_add,
            show d+1+(k-1-d)=k by omega]
      _ ≤ X^k * 2^(3*k+d) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
end
#print axioms weight_cut
#print axioms relation
#print axioms sign
end E68.Adjacent
