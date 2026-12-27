import LaneProfile
namespace E68.Lane
open Finset PowerSeries E68.Vert Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
def block (F : Ser) (D : ℝ) (j : ℕ) : Ser :=
  X*mk (fun i => D^j * coeff (j+(i+1)) F)
theorem block_low (F : Ser) (D : ℝ) (j : ℕ) : (block F D j).constantCoeff = 0 := by
  simp [block]
theorem block_coeff (F : Ser) (D : ℝ) (j n : ℕ) :
    coeff (n+1) (block F D j) = D^j * coeff (j+(n+1)) F := by
  rw [block,coeff_succ_X_mul,coeff_mk]

variable {ι : Type} {l : Filter ι} {F Z : ι → Ser} {u v D : ι → ℝ}
theorem AF2 (j : ℕ) (hz : ∀ i, Undo (F i) (Z i))
    (h1 : ∀ i, coeff 1 (F i) = u i) (h2 : ∀ i, coeff 2 (F i) = v i)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hd : ∀ i, D i ≠ 0) (hf : ∀ i, coeff (j+1) (F i) ≠ 0)
    (hs : ∀ k : ℕ, Tendsto (fun i =>
       coeff (k+3) (F i) * (u i)^(k+1) / (v i)^(k+2)) l (𝓝 0))
    (ha : ∀ k : ℕ, Tendsto (fun i =>
       coeff (j+(k+2)) (F i) * (u i)^(k+1) /
          (coeff (j+1) (F i)*(v i)^(k+1))) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => coeff (k+1) (atS (Z i) (block (F i) (D i) j)) *
      ((u i)^2/v i)^(k+1) / (D i ^j * coeff (j+1) (F i) * u i/v i))
      l (𝓝 ((-1:ℝ)^k*catalan k)) := by
  have ho (i) := zoom_one (h1 i) (hu i) (hv i)
  have hx (i) := inverse (low_size (hz i).low (u i/v i) ((u i)^2/v i))
    (show coeff 1 (zoom (F i) (u i) (v i)) ≠ 0 by rw [ho];norm_num)
  choose W hW using hx
  have hq := zoom_lim (fun i => (hz i).low) h1 h2 hu hv hs
  let T (i) := block (F i) (D i) j
  let t (i) := D i ^j * coeff (j+1) (F i)
  have ht (i) : t i ≠ 0 := mul_ne_zero (pow_ne_zero _ (hd i)) (hf i)
  have h0 (i) : (T i).constantCoeff = 0 := block_low _ _ _
  have hm (i) : coeff 1 (T i) = t i := block_coeff _ _ _ 0
  have ha' (n : ℕ) : Tendsto (fun i =>
       coeff (n+2) (T i) * (u i)^(n+1) / (t i*(v i)^(n+1))) l (𝓝 0) := by
    apply (ha n).congr'
    filter_upwards with i
    rw [show T i = block (F i) (D i) j from rfl,block_coeff]
    unfold t
    have := hd i;have := hf i;have := hv i
    field_simp
  have hl := cat_limit hW ho hq (aim_lim h0 hm hu hv ht ha') k
  apply hl.congr'
  filter_upwards with i
  exact scaled_coeff (hz i) (div_ne_zero (pow_ne_zero _ (hu i)) (hv i))
    (hW i) (T i) (t i*u i/v i) (k+1)

#print axioms block_coeff
#print axioms AF2
end
end E68.Lane
