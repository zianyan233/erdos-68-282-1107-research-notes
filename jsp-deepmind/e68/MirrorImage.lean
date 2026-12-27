import MirrorDigits

namespace E68.Mirror
open E68.Differences E68.Hyper E68.Stair Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {h : ℝ} {z z' : ℤ} {e e' : ℕ → ℤ}

theorem Digits.unique (hd : Digits h z e) (hd' : Digits h z' e') :
    z = z' ∧ ∀ n, 3 ≤ n → e n = e' n := by
  have hw (n : ℕ) (hn : 2 ≤ n) : σ e n = σ e' n := by
    obtain ⟨u,hu⟩ := hd.int hn
    obtain ⟨v,hv⟩ := hd'.int hn
    have hh : |(u:ℝ)-v| < 1 := by
      rw [show (u:ℝ)-v = σ e' n - σ e n by linarith]
      apply lt_of_le_of_lt (abs_sub _ _)
      linarith [σbound hd.1 hn,σbound hd'.1 hn,ρhalf hn]
    have : |u-v| < (1:ℤ) := by exact_mod_cast hh
    have : u = v := by rw [abs_lt] at this; omega
    rw [←hu,←hv,this]
  constructor
  · have hz := hd.2.unique (σtwo hd.1)
    have hz' := hd'.2.unique (σtwo hd'.1)
    have : (z:ℝ) = z' := by linarith [hw 2 le_rfl]
    exact_mod_cast this
  · rintro (_|n) hn
    · omega
    have : (e (n+1):ℝ) = e' (n+1) := by
      have hs := σstep hd.1 (by omega : 2 ≤ n)
      rw [hw _ (by omega),hw _ (by omega)] at hs
      linarith [σstep hd'.1 (by omega : 2 ≤ n)]
    exact_mod_cast this

theorem Digits.perturb (hd : Digits h z e) {n : ℕ} (hn : 2 ≤ n) :
    Int.fract (n.factorial*(X+h)) = r 1 n + σ e n := by
  obtain ⟨u,hu⟩ := hd.int hn
  have hb := abs_le.mp (σbound hd.1 hn)
  rw [mul_add,←Int.fract_fract_add,fractX hn,←Int.fract_sub_intCast _ u,
    add_sub_assoc,hu]
  exact Int.fract_eq_self.mpr ⟨by linarith,by linarith [ρhalf hn]⟩

theorem Digits.transfer (hd : Digits h z e) :
    HasSum (fun t : ℕ => (e (t+3):ℝ)/(d (t+3):ℝ)) (F (X+h) - S - z) := by
  let v := fun t : ℕ => σ e (t+2)/(d (t+2):ℝ)
  have hv : Summable v := by
    apply dsum.summable.of_norm_bounded
    intro t
    have hn : 2 ≤ t+2 := by omega
    unfold v; rw [Real.norm_eq_abs,abs_div,abs_of_pos (dr hn)]
    exact div_le_div_of_nonneg_right (by linarith [σbound hd.1 hn,ρhalf hn]) (dr hn).le
  have hc := hv.hasSum.sub ((hasSum_nat_add_iff' 1).mpr hv.hasSum)
  have hf := hc.sub ((colsum (X+h)).hasSum.sub (colsum X).hasSum)
  have he : v 0 = σ e 2 := by norm_num [v,d,Nat.factorial]
  rw [sum_range_one,he] at hf
  have hs := hd.2.unique (σtwo hd.1)
  have hw : F (X+h) - S - z = (∑' t, v t) - ((∑' t, v t)-σ e 2) -
      ((∑' t, col (X+h) t)-(∑' t, col X t)) := by
    rw [←FX,F,F]; linarith
  rw [hw]
  apply hf.congr_fun
  intro t
  have hn : 2 ≤ t+2 := by omega
  simp only [col,v,hd.perturb hn,fractX hn,δ,show t+1+2=t+2+1 by omega]
  rw [eq_sub_iff_add_eq.mpr (σstep hd.1 hn)]
  ring

theorem Digits.image (hd : Digits h z e) :
    let y := (z:ℝ) + ∑' t : ℕ, (e (t+3):ℝ)/(d (t+3):ℝ)
    F (X+h) = S+y ∧ F (X-h) = S-y := by
  dsimp only
  rw [hd.transfer.tsum_eq]
  constructor <;> linarith [hd.mirror]

#print axioms Digits.unique
#print axioms Digits.perturb
#print axioms Digits.transfer
#print axioms Digits.image
end
end E68.Mirror
