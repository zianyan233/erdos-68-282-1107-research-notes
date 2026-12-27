import VertGap
namespace E68.Vert
open Finset PowerSeries E68.Hyper
noncomputable section
set_option maxHeartbeats 1300000

def box (m x t : ℕ) := ∑ p ∈ Bins.group m x t, (atom p:ℝ)
def form (m x : ℕ) : Ser := X*mk (fun i => box m x (i+1))
def delta (m x D : ℕ) (U : ℤ) : Ser :=
  C (D:ℝ)*mk (fun i => box m x (i+1))-C (U:ℝ)

theorem decomp (m x D : ℕ) (U : ℤ) :
    C (D:ℝ)*form m x = X*(C (U:ℝ)+delta m x D U) := by unfold form delta;ring
theorem entry (m x n : ℕ) : coeff (n+1) (form m x) = box m x (n+1) := by
  rw [form,coeff_succ_X_mul,coeff_mk]

theorem paid {m x D : ℕ} (hD : 1 ≤ D) (h : Bins.Paid m x D 1) :
    (D:ℝ)*box m x 1 = Bins.loads m x D 1 ∧
      coeff 0 (delta m x D (Bins.loads m x D 1)) = 0 := by
  have he : (D:ℝ)*box m x 1 = Bins.loads m x D 1 := by
    have hh := Bins.load hD h 1 le_rfl
    rw [Bins.bins,pow_one] at hh
    rw [box,←hh,mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
  refine ⟨he,?_⟩
  rw [delta,map_sub,coeff_C_mul,coeff_mk,he]
  simp

def sample (b : ℕ) (m x D : ℕ) (c B : Row) :=
  C (D:ℝ)*(form m x * put b (re B) (form m x)) + X * put b (re c) (form m x)

theorem read (N b m x D : ℕ) (U : ℤ) (c B : Row) :
    mass (N+1) (sample b m x D c B) =
      mass N (obj b (form m x) (delta m x D U) U c B) := by
  rw [sample,original _ _ _ _ _ _ _ (decomp m x D U),mass,sum_range_succ']
  simp [coeff_succ_X_mul,coeff_zero_X_mul,mass]

#print axioms entry
#print axioms paid
#print axioms read
end
end E68.Vert
