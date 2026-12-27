import VertFactor
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1500000
variable {N b i : ℕ} {u ρ y : ℝ} {U : ℤ} {B c : Row} {f g : Ser}

theorem hole (hz : B (i+1) = 0) (hv : ht b (V U c B y) < 1) (u : ℝ) :
    coeff (i+2) (put b (V U c B y) (lin u)) = 0 := by
  rw [diag]
  split
  · rename_i hi
    have he : V U c B y (i+2) = (J U c B (i+2):ℝ) := by
      simp only [V,re,raise,hz,Int.cast_zero,mul_zero,add_zero]
    have h := lt_of_le_of_lt (ht_le _ hi) hv
    rw [he] at h
    rw [he,force h,Int.cast_zero,zero_mul]
  · rfl

def toy (b : ℕ) (u ρ : ℝ) (T L : ℕ → ℝ) : Ser :=
  put b T (lin u) - C ρ * (X^2 * put b L (lin u))

theorem top (hb : b+1 ≤ N) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hB : B b = 0) (hl : Live b c B) (hv : ht b (V U c B y) < 1) (ρ : ℝ) :
    |ρ| * u^b ≤ mass N (toy b u ρ (V U c B y) (re B)) := by
  obtain ⟨i,hi,hn,hz⟩ := endpt hB hl hv
  apply le_trans _ (pick _ (i:=i+2) (by omega))
  rw [toy,map_sub,hole hz hv,zero_sub,abs_neg,coeff_C_mul,coeff_X_pow_mul,
    diag,ite_eq_left hi.le,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hx : 1 ≤ |re B i| := le_of_not_gt (fun h => hn (force h))
  exact (pow_le_pow_of_le_one hu hu' hi.le).trans
    (le_mul_of_one_le_left (pow_nonneg hu _) hx)

theorem toy_error (hB : B b = 0) (hf : mass N f ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (g : Ser) (U : ℤ) (c : Row) (ρ y : ℝ) :
    mass N (obj b f g U c B - toy b u ρ (V U c B y) (re B)) ≤
      b*mass N (f-lin u)*ht b (V U c B y) +
      mass N (rem f g y+C ρ*X^2)*ht b (re B) +
      |ρ| * (b*mass N (f-lin u)*ht b (re B)) := by
  rw [splitObj hB f g U c y]
  let v := V U c B y
  let R := rem f g y
  let L := re B
  have he : put b v f + R * put b L f - toy b u ρ v L =
      (put b v f - put b v (lin u)) + (R+C ρ*X^2)*put b L f -
      C ρ * (X^2 * (put b L f - put b L (lin u))) := by unfold toy;ring
  rw [he]
  apply (dif _ _ _).trans
  apply add_le_add
  · apply (tri _ _ _).trans
    exact add_le_add (put_err _ _ hf (lin_le N hu hu'))
      ((prod _ _ _).trans (mul_le_mul_of_nonneg_left (put_le _ _ hf) (nn _ _)))
  · rw [scale]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (prod _ _ _).trans
    have hx : mass N (X:Ser) ≤ 1 := by
      simpa [lin] using (lin_le N (u:=1) zero_le_one le_rfl)
    exact (mul_le_of_le_one_left (nn _ _) (pow_small hx 2)).trans
      (put_err _ _ hf (lin_le N hu hu'))

#print axioms top
#print axioms toy_error
end
end E68.Vert
