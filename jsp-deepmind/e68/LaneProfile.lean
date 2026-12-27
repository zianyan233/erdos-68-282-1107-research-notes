import LaneScale
namespace E68.Lane
open Finset PowerSeries E68.Vert Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type} {l : Filter ι} {F T Z : ι → Ser} {u v t : ι → ℝ}

def zoom (F : Ser) (u v : ℝ) := resize F (u/v) (u^2/v)
def aim (T : Ser) (u v t : ℝ) := resize T (u/v) (t*u/v)

theorem zoom_one {F : Ser} {u v : ℝ} (h : coeff 1 F = u) (hu : u ≠ 0) (hv : v ≠ 0) :
    coeff 1 (zoom F u v) = 1 := by rw [zoom,size_at,h];field_simp

theorem zoom_lim (h0 : ∀ i, (F i).constantCoeff = 0)
    (h1 : ∀ i, coeff 1 (F i) = u i) (h2 : ∀ i, coeff 2 (F i) = v i)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hs : ∀ k : ℕ, Tendsto (fun i =>
       coeff (k+3) (F i) * (u i)^(k+1) / (v i)^(k+2)) l (𝓝 0)) :
    Cvg l (fun i => zoom (F i) (u i) (v i)) quad := by
  rintro (_|_|_|k)
  · simp only [coeff_zero_eq_constantCoeff_apply,zoom,low_size (h0 _),quad,
      map_add,map_pow,constantCoeff_X];norm_num;exact tendsto_const_nhds
  · simp only [show ∀ i, coeff 1 (zoom (F i) (u i) (v i)) = 1 from
      fun i => zoom_one (h1 i) (hu i) (hv i),quad,map_add,coeff_X,coeff_X_pow]
    norm_num;exact tendsto_const_nhds
  · have hx (i) : coeff 2 (zoom (F i) (u i) (v i)) = 1 := by
      rw [zoom,size_at,h2];have := hu i;have := hv i;field_simp
    simp only [hx,quad,map_add,coeff_X,coeff_X_pow];norm_num;exact tendsto_const_nhds
  · have hx (i) : coeff (k+3) (zoom (F i) (u i) (v i)) =
        coeff (k+3) (F i) * (u i)^(k+1) / (v i)^(k+2) := by
      rw [zoom,size_at,div_pow,pow_add,pow_add (v i),pow_succ (u i),pow_add (v i)]
      have := hu i;have := hv i;field_simp;ring
    have hz : coeff (k+3) quad = 0 := by
      rw [quad,map_add,coeff_X,coeff_X_pow,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    simp_rw [hx,hz]
    exact hs k

theorem aim_lim (h0 : ∀ i, (T i).constantCoeff = 0) (h1 : ∀ i, coeff 1 (T i) = t i)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hs : ∀ k : ℕ, Tendsto (fun i =>
       coeff (k+2) (T i) * (u i)^(k+1) / (t i*(v i)^(k+1))) l (𝓝 0)) :
    Cvg l (fun i => aim (T i) (u i) (v i) (t i)) X := by
  rintro (_|_|k)
  · simp only [coeff_zero_eq_constantCoeff_apply,aim,low_size (h0 _),constantCoeff_X]
    exact tendsto_const_nhds
  · have hx (i) : coeff 1 (aim (T i) (u i) (v i) (t i)) = 1 := by
      rw [aim,size_at,h1];have := hu i;have := hv i;have := ht i;field_simp
    simp only [hx,coeff_X];norm_num;exact tendsto_const_nhds
  · have hx (i) : coeff (k+2) (aim (T i) (u i) (v i) (t i)) =
        coeff (k+2) (T i) * (u i)^(k+1) / (t i*(v i)^(k+1)) := by
      rw [aim,size_at,div_pow,pow_succ,pow_succ (v i)]
      have := hu i;have := hv i;have := ht i;field_simp
    have hz : coeff (k+2) (X:Ser) = 0 := by rw [coeff_X,ite_eq_right (by omega)]
    simp_rw [hx,hz]
    exact hs k

#print axioms zoom_lim
#print axioms aim_lim
end
end E68.Lane
