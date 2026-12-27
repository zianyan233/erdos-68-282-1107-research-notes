import SlideColumn
import SlideAir
import SlideRead
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1600000

variable {u : ℕ → ℕ} {K n r H s J L : ℕ} {v : Slot K r → ℤ}

def total (K n r H : ℕ) := (dim K*(r+1))*H*K^n
def V (K n r H J L : ℕ) : ℝ := ((r.factorial:ℝ)*total K n r H)*air K J L*2

theorem coefficient (hu : Fits u K n) (hp : 0 < K) (hv : ∀ x, |v x| ≤ H) (t : ℕ) :
    |(t.factorial:ℚ) * PowerSeries.coeff t (jet (cutG u) (build v))| ≤
      (total K n r H:ℚ)*(2*(K:ℚ))^t := by
  rw [build_coeff]
  apply (abs_sum_le_sum_abs ..).trans
  let D := (H:ℚ)*((K:ℚ)^n*(2*K)^t)
  apply le_trans (b:=∑ _ : Slot K r, D)
  · refine sum_le_sum ?_
    intro x _
    obtain ⟨h0,h1⟩ := weight_bounds hu hp t x
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_mul (by exact_mod_cast hv x) h1 h0 (by positivity)
  · rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,total,dim]
    unfold D
    push_cast;exact le_of_eq (by ring)

theorem power (u : ℕ → ℕ) (P : Row (Key K)) (t s : ℕ) :
    PowerSeries.coeff t (jet (cutG u) (tower (sys u K) P s)) =
      (t:ℚ)^s*PowerSeries.coeff t (jet (cutG u) P) := by
  induction s with
  | zero => simp [tower]
  | succ s ih => rw [tower,jet_flow (slide_solves u K),ih,pow_succ',mul_assoc]

theorem guard (hu : Fits u K n) (hp : 0 < K) (hv : ∀ x, |v x| ≤ H) (t s : ℕ) :
    |(r.factorial:ℝ)*↑(PowerSeries.coeff t
      (jet (cutG u) (tower (sys u K) (build v) s)):ℚ)| ≤
        ((r.factorial:ℝ)*total K n r H)*air K s t := by
  have hc :
      |(t.factorial:ℝ) * ↑(PowerSeries.coeff t (jet (cutG u) (build v)):ℚ)| ≤
        (total K n r H:ℝ)*(2*(K:ℝ))^t := by exact_mod_cast coefficient hu hp hv t
  have hf : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [abs_mul,abs_of_pos hf] at hc
  rw [power,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ)^s),air,←mul_div_assoc,
    le_div_iff₀ hf]
  have hh := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ r.factorial*(t:ℝ)^s by positivity)
  linarith only [hh]

theorem aim (hu : Fits u K n) (hp : 0 < K) (hv : ∀ x, |v x| ≤ H)
    (hz : quiet (jet (cutG u) (build v)) L) (hs : s ≤ J) (hj : 2*J ≤ L) (hl : 8*K ≤ L)
    {y : Key K → ℝ} (hy : ∀ a, Reads (cutG u a) (y a)) {w : Key K → ℤ}
    (hw : ∀ i, (r.factorial:ℚ)*(tower (sys u K) (build v) s i).eval 1 = w i) :
    |∑ i, (w i:ℝ)*y i| ≤ V K n r H J L := by
  apply air_total hp hs hj hl (by positivity) (read_scaled hy _ hw) _ (fun t => guard hu hp hv t s)
  intro t ht
  rw [quiet_tower (slide_solves u K) hz s t ht,Rat.cast_zero,mul_zero]

#print axioms coefficient
#print axioms aim
end
end E68.Slide
