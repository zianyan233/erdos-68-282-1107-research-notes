import FrontWidth

namespace E68.Front
noncomputable section
set_option maxHeartbeats 1650000

def tight (s t : ℕ) (x y z : ℝ) (a b c : ℤ) :=
  |a| ≤ H s t ∧ |b| ≤ H s t ∧ |c| ≤ H s t ∧
    (H s t:ℝ)^65 * |dot a b c x y z| ≤ 1

theorem stable {s t : ℕ} {x y z u v w : ℝ} {a b c : ℤ} (hs : 8 ≤ s)
    (hx : (H s t:ℝ)^72 * |u-x| ≤ 6*(H s t:ℝ))
    (hy : (H s t:ℝ)^72 * |v-y| ≤ 6*(H s t:ℝ))
    (hz : (H s t:ℝ)^72 * |w-z| ≤ 6*(H s t:ℝ))
    (ht : tight s t u v w a b c) : short s t x y z a b c := by
  obtain ⟨ha,hb,hc,ht⟩ := ht
  refine ⟨ha,hb,hc,?_⟩
  let K := (H s t:ℝ)
  have hk : 8 ≤ K := by dsimp only [K]; exact_mod_cast h8 hs t
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  have hh (m : ℤ) (hm : |m| ≤ H s t) (p : ℝ) (hp : K^72 * |p| ≤ 6*K) :
      K^72 * |(m:ℝ)*p| ≤ 6*K^2 := by
    rw [abs_mul,mul_left_comm]
    have hmn : |(m:ℝ)| ≤ K := by dsimp only [K]; exact_mod_cast hm
    calc
      _ ≤ K * (6*K) := by gcongr
      _ = _ := by ring
  have hE : K^72 * |dot a b c (u-x) (v-y) (w-z)| ≤ 18*K^2 := by
    rw [dot]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ K^72)).trans ?_
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (by positivity : 0 ≤ K^72)) (hh c hc _ hz)).trans ?_
    rw [mul_add]
    linarith only [hh a ha _ hx,hh b hb _ hy]
  have ht' : K^72 * |dot a b c u v w| ≤ K^7 := by
    calc
      _ = K^7 * ((H s t:ℝ)^65 * |dot a b c u v w|) := by change _ = K^7*(K^65*_);ring
      _ ≤ K^7*1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := mul_one _
  have hl : K^2*18 ≤ K^7 := by
    have hf : 18 ≤ K^5 := by
      calc
        _ ≤ (8:ℝ)^5 := by norm_num
        _ ≤ _ := by gcongr
    simpa only [←pow_add] using mul_le_mul_of_nonneg_left hf (show 0 ≤ K^2 by positivity)
  change K^64 * |dot a b c x y z| ≤ 1
  apply le_of_mul_le_mul_left _ (show 0 < K^8 by positivity)
  calc
    _ = K^72 * |dot a b c u v w - dot a b c (u-x) (v-y) (w-z)| := by
      rw [show dot a b c u v w - dot a b c (u-x) (v-y) (w-z) =
        dot a b c x y z by unfold dot;ring];ring
    _ ≤ K^72 * (|dot a b c u v w| + |dot a b c (u-x) (v-y) (w-z)|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ K^7 * 2 := by rw [mul_add];linarith only [ht',hE,hl]
    _ ≤ K^7 * K := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end
#print axioms stable
end E68.Front
