import LaneCat
namespace E68.Lane
open Finset PowerSeries E68.Vert Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type} {l : Filter ι} {F T Z : ι → Ser} {f t z : Ser}

def Cvg (l : Filter ι) (F : ι → Ser) (f : Ser) :=
  ∀ n : ℕ, Tendsto (fun i => coeff n (F i)) l (𝓝 (coeff n f))

theorem Cvg.mul (h : Cvg l F f) (h' : Cvg l T t) :
    Cvg l (fun i => F i*T i) (f*t) := by
  intro n
  simp only [coeff_mul]
  exact tendsto_finsetSum _ (fun p _ => (h p.1).mul (h' p.2))

theorem Cvg.pow (h : Cvg l F f) (k : ℕ) :
    Cvg l (fun i => (F i)^k) (f^k) := by
  induction k with
  | zero => intro n;simp only [pow_zero];exact tendsto_const_nhds
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem revert (hh : ∀ i, Undo (F i) (Z i)) (hi : ∀ i, coeff 1 (F i) = 1)
    (h : Cvg l F f) (h' : Cvg l T t) (hz : Undo f z) (h1 : coeff 1 f = 1) :
    Cvg l (fun i => atS (Z i) (T i)) (atS z t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he (i) := solve (hh i) (hi i) (T i) n
    simp_rw [he,solve hz h1 t n]
    apply Tendsto.sub (h' n)
    apply tendsto_finsetSum
    intro d hd
    exact (ih d (mem_range.mp hd)).mul (h.pow d n)

theorem cat_limit (hh : ∀ i, Undo (F i) (Z i)) (hi : ∀ i, coeff 1 (F i) = 1)
    (h : Cvg l F quad) (h' : Cvg l T X) (k : ℕ) :
    Tendsto (fun i => coeff (k+1) (atS (Z i) (T i))) l (𝓝 ((-1:ℝ)^k * catalan k)) := by
  obtain ⟨z,hz⟩ := exists_quad
  have h1 : coeff 1 quad = 1 := by rw [quad,map_add,coeff_X,coeff_X_pow];norm_num
  have hx : atS z X = z := by rw [ins hz.low',toX]
  have hs := revert hh hi h h' hz h1 (k+1)
  rw [hx,cat hz] at hs
  exact hs

theorem cat_ne (hh : ∀ i, Undo (F i) (Z i)) (hi : ∀ i, coeff 1 (F i) = 1)
    (h : Cvg l F quad) (h' : Cvg l T X) (k : ℕ) :
    ∀ᶠ i in l, (1:ℝ)/2 < |coeff (k+1) (atS (Z i) (T i))| := by
  have hp : (1:ℝ) ≤ catalan k := by exact_mod_cast cat_pos k
  apply (cat_limit hh hi h h' k).abs.eventually (lt_mem_nhds _)
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (show (0:ℝ) ≤ catalan k by positivity)]
  linarith

#print axioms revert
#print axioms cat_limit
#print axioms cat_ne
end
end E68.Lane
