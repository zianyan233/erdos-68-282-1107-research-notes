import PhaseTape

namespace E68.Phase
open Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem zeroInt {z : ℤ} (h : |(z:ℝ)| < 1) : z = 0 := by
  have h' : |z| < (1:ℤ) := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

def mix (f : ℕ → ℝ) (K : ℕ) (b : ℕ → ℤ) := ∑ i ∈ range K, (b i:ℝ)*f i

theorem strip {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C)
    {K : ℕ} {b : ℕ → ℤ} {z : ℤ} (hb : ∀ i < K, 4*|(b i:ℝ)| * C ≤ A)
    (he : |mix f K b - z| ≤ (1/2)/A^K) :
    z = 0 ∧ ∀ i < K, b i = 0 := by
  have ha := hf.large
  have hp : 0 < A := by linarith
  induction K with
  | zero =>
    have h : |(z:ℝ)| ≤ 1/2 := by simpa [mix] using he
    exact ⟨zeroInt (by linarith),by simp⟩
  | succ K ih =>
    have hq := hb K (by omega)
    have h1 : 0 < A^(K+1) := by positivity
    have hm : |(b K:ℝ)*f K| ≤ (A/4)/A^(K+1) := by
      rw [abs_mul,abs_of_pos (hf.pos _)]
      refine (mul_le_mul_of_nonneg_left (hf.high K) (abs_nonneg _)).trans ?_
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hq]) h1.le
    rw [mix,sum_range_succ,add_sub_right_comm] at he
    have h2 : |mix f K b-z| ≤ (1/2)/A^K := by
      calc
        _ ≤ |mix f K b - z + (b K:ℝ)*f K| + |(b K:ℝ)*f K| := by
          simpa using abs_sub (mix f K b-z+(b K:ℝ)*f K) ((b K:ℝ)*f K)
        _ ≤ (1/2)/A^(K+1)+(A/4)/A^(K+1) := add_le_add he hm
        _ ≤ _ := by
          rw [←add_div,pow_succ]
          field_simp;linarith
    obtain ⟨hz,hb'⟩ := ih (fun i hi => hb _ (by omega)) h2
    have he' : mix f K b = 0 := sum_eq_zero (fun i hi => by rw [hb' i (mem_range.mp hi)]; simp)
    change |mix f K b - z + (b K:ℝ)*f K| ≤ _ at he
    rw [he',hz,Int.cast_zero,sub_zero,zero_add,abs_mul,abs_of_pos (hf.pos _)] at he
    have he₁ := (mul_le_mul_of_nonneg_left (hf.low K) (abs_nonneg (b K:ℝ))).trans he
    rw [←mul_div_assoc,mul_one] at he₁
    have he₂ := (div_le_div_iff_of_pos_right h1).mp he₁
    refine ⟨hz,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact hb' i h
    · exact zeroInt (by linarith)

def lock (f : ℕ → ℝ) (R B A : ℝ) (K : ℕ) (a : ℤ) (b : ℕ → ℤ) (z : ℤ) : Prop :=
  |(a:ℝ)| ≤ B ∧ (∀ i < K, |(b i:ℝ)| ≤ B) ∧
  |a*R+mix f K b-z| ≤ (1/(8*B))/A^K

theorem directed {f : ℕ → ℝ} {A C B R : ℝ} (hf : Tape f A C)
    (hB : 1 ≤ B) (hA : 8*C*B^2 ≤ A) {K : ℕ}
    {a d z w : ℤ} {b e : ℕ → ℤ}
    (h : lock f R B A K a b z) (h' : lock f R B A K d e w) :
    d*z = a*w ∧ ∀ i < K, d*b i = a*e i := by
  have hp : 0 < A := by linarith [hf.large]
  have hb : 0 < B := by linarith
  have hc : 0 < C := by linarith [hf.one]
  obtain ⟨ha,hb',hu⟩ := h
  obtain ⟨hd,he,hv⟩ := h'
  have hw : ∀ i < K, 4*|(↑(d*b i-a*e i:ℤ):ℝ)| * C ≤ A := by
    intro i hi
    push_cast
    have hm := abs_sub ((d:ℝ)*b i) ((a:ℝ)*e i)
    rw [abs_mul,abs_mul] at hm
    have hm' := hm.trans (add_le_add (mul_le_mul hd (hb' i hi) (abs_nonneg _) hb.le)
      (mul_le_mul ha (he i hi) (abs_nonneg _) hb.le))
    linarith only [hA,mul_le_mul_of_nonneg_right hm' hc.le]
  have ht : mix f K (fun i => d*b i-a*e i) - (↑(d*z-a*w:ℤ):ℝ) =
      d*(a*R+mix f K b-z)-a*(d*R+mix f K e-w) := by
    simp only [mix,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
    ring
  have hm : |mix f K (fun i => d*b i-a*e i) - (↑(d*z-a*w:ℤ):ℝ)| ≤ (1/2)/A^K := by
    rw [ht]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hd hu (abs_nonneg _) hb.le)
      (mul_le_mul ha hv (abs_nonneg _) hb.le)).trans ?_
    field_simp;norm_num
  obtain ⟨hh,hi⟩ := strip hf (b:= fun i => d*b i-a*e i) hw hm
  exact ⟨sub_eq_zero.mp hh,fun i h => sub_eq_zero.mp (hi _ h)⟩

end
#print axioms strip
#print axioms directed
end E68.Phase
