import TorusTurn
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail Polynomial Finset
noncomputable section
set_option maxHeartbeats 1650000

def edge (l : ℕ) (f : Series) : Poly := PowerSeries.trunc l ((1-z)*f)
theorem edge_mod (l : ℕ) (f : Series) :
    z^l ∣ (1-z)*f - (edge l f:Series) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  rw [edge,map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,ite_eq_left hi,sub_self]

theorem edge_cap {r l : ℕ} {b : ℚ} {f : Series}
    (ht : ∀ i, r ≤ i → i < l → cf i f=b) :
    (edge l f).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [edge,PowerSeries.coeff_trunc]
  split
  · rename_i hg
    rcases i with _ | i
    · omega
    rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul]
    exact sub_eq_zero.mpr ((ht (i+1) (by omega) hg).trans (ht i (by omega) (by omega)).symm)
  · rfl

theorem edge_one (f : Series) (l : ℕ) :
    eval 1 (edge (l+1) f) = cf l f := by
  have hx : edge (l+1) f =
      PowerSeries.trunc (l+1) f - X * PowerSeries.trunc l f := by
    ext i
    rw [edge,coeff_sub,PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,sub_mul,one_mul,map_sub]
    cases i with
    | zero => simp [z]
    | succ i =>
      rw [PowerSeries.coeff_succ_X_mul,coeff_X_mul,PowerSeries.coeff_trunc]
      split <;> simp [*] <;> intro <;> omega
  have hy : PowerSeries.trunc (l+1) f - PowerSeries.trunc l f =
      C (cf l f) * X^l := by
    ext i
    rw [coeff_sub,PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,coeff_C_mul,coeff_X_pow]
    by_cases hi : i=l
    · simp [hi,cf]
    · by_cases h : i<l
      · simp [h,hi,Nat.lt_succ_of_lt h]
      · simp [h,hi,show ¬i<l+1 by omega]
  rw [hx,eval_sub,eval_mul,eval_X,one_mul,←eval_sub,hy,eval_mul,eval_C,eval_pow,eval_X,
    one_pow,mul_one]

variable {ι : Type} [Fintype ι]
def pull (G Y : ι → Series) : Series := ∑ i, G i * Y i
theorem reverse_mod (l : ℕ) (G Y : ι → Series) :
    z^l ∣ pull G (fun i => (edge l (Y i):Series)) - (edge l (pull G Y):Series) := by
  have hx : z^l ∣ (1-z)*pull G Y - pull G (fun i => (edge l (Y i):Series)) := by
    rw [pull,pull,mul_sum,←sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [mul_left_comm,←mul_sub]
    exact dvd_mul_of_dvd_right (edge_mod l _) _
  have h := dvd_sub (edge_mod l (pull G Y)) hx
  rwa [sub_sub_sub_cancel_left] at h

theorem reverse_line {r l : ℕ} (hr : r ≤ l) (G Y : ι → Series)
    (b : ι → ℚ) (a : ℚ)
    (hb : ∀ j i, r ≤ i → i ≤ l → cf i (Y j)=b j)
    (ha : ∀ i, r ≤ i → i ≤ l → cf i (pull G Y)=a) :
    ∃ C : ι → Poly, ∃ V : Poly, (∀ j, (C j).natDegree ≤ r ∧ eval 1 (C j)=b j) ∧
      V.natDegree ≤ r ∧ eval 1 V=a ∧
      z^(l+1) ∣ pull G (fun i => (C i:Series)) - (V:Series) := by
  refine ⟨fun i => edge (l+1) (Y i),edge (l+1) (pull G Y),?_,?_,?_,reverse_mod _ _ _⟩
  · intro j
    exact ⟨edge_cap (b:=b j) (fun i h1 h2 => hb j i h1 (by omega)),
      (edge_one _ l).trans (hb j l hr le_rfl)⟩
  · exact edge_cap (b:=a) (fun i h1 h2 => ha i h1 (by omega))
  · exact (edge_one _ l).trans (ha l hr le_rfl)

end
#print axioms edge_one
#print axioms reverse_mod
#print axioms reverse_line
end E68.Torus
