import PartGrowth

namespace E68.Part
open Finset Filter
noncomputable section
set_option maxHeartbeats 1200000

def seq (p q : ℚ) (N : ℕ) := ∑ j ∈ range N, col p q j
def normSeq (p q : ℚ) (N : ℕ) : ℝ := normF N * seq p q (N+2)

theorem norm_limit (p q : ℚ) : Tendsto (normSeq p q) atTop (nhds ((p:ℝ)-q*Hyper.S)) := by
  have hs : Tendsto (fun N => (p:ℝ) - q * (∑ i ∈ range N, reci i))
      atTop (nhds ((p:ℝ)-q*Hyper.S)) :=
    (Hyper.originalSummable.hasSum.tendsto_sum_nat.const_mul (q:ℝ)).const_sub (p:ℝ)
  let T := Real.exp Hyper.S * bound p q 2
  have ht : Tendsto (fun N : ℕ => T*(1/2:ℝ)^N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul T
  have hu : Tendsto (fun N => normF N*((rect p q N:ℝ) - (diag p q (N+1):ℝ)))
      atTop (nhds 0) := by
    apply squeeze_zero_norm (fun N => ?_) ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (zero_le_one.trans (norm_bound N).1),
      div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    unfold T
    rw [mul_assoc,mul_comm _ ((2:ℝ)^N)]
    exact mul_le_mul (norm_bound N).2 (rect_diag (by norm_num) N p q)
      (by positivity) (by positivity)
  have hv := hs.sub hu
  rw [sub_zero] at hv
  apply hv.congr' (Eventually.of_forall _)
  intro N
  rw [← rect_norm,mul_sub,sub_sub_cancel]
  rfl

def cut (p q : ℚ) (k : ℕ) := seq p q (tri k)

theorem cut_ev {p q : ℚ} {c : ℝ} (hc : c < (p:ℝ)-q*Hyper.S) :
    ∀ᶠ k in atTop, c < normF (tri k-2) * (cut p q k:ℝ) := by
  have hT : Tendsto (fun k => tri k-2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n+2)] with k hk
    have ht : k ≤ tri k := tri_mono.id_le k
    omega
  filter_upwards [((norm_limit p q).comp hT).eventually_const_lt hc,
    eventually_ge_atTop 2] with k h hk
  have ht : k ≤ tri k := tri_mono.id_le k
  simpa only [Function.comp_apply,normSeq,Nat.sub_add_cancel (show 2 ≤ tri k by omega),cut] using h

theorem cut_ev' {p q : ℚ} {c : ℝ} (hc : (p:ℝ)-q*Hyper.S < c) :
    ∀ᶠ k in atTop, normF (tri k-2) * (cut p q k:ℝ) < c := by
  have hT : Tendsto (fun k => tri k-2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n+2)] with k hk
    have ht : k ≤ tri k := tri_mono.id_le k
    omega
  filter_upwards [((norm_limit p q).comp hT).eventually_lt_const hc,
    eventually_ge_atTop 2] with k h hk
  have ht : k ≤ tri k := tri_mono.id_le k
  simpa only [Function.comp_apply,normSeq,Nat.sub_add_cancel (show 2 ≤ tri k by omega),cut] using h

end
#print axioms norm_limit
#print axioms cut_ev
#print axioms cut_ev'
end E68.Part
