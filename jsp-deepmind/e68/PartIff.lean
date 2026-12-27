import PartWave

namespace E68.Part
open Finset Filter
noncomputable section
set_option maxHeartbeats 1250000

theorem Z_neg {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) (he : (p:ℝ) = q*Hyper.S)
    {k : ℕ} (hk : 4 ≤ k) : Z p q k < 0 := by
  by_contra! hx
  have h1 : 0 < Z p q (k+2) := hx.trans_lt (Z_mono hp hq hk)
  let a := (Z p q (k+2):ℝ)
  have ha : 0 < a := by unfold a;exact_mod_cast h1
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((cut_ev (p:=p) (q:=q) (show -a < (p:ℝ)-q*Hyper.S by linarith)).and
      (cut_ev' (show (p:ℝ)-q*Hyper.S < a by linarith)))
  let m := k+2+2*N
  have hu : |normF (tri m-2)*(cut p q m:ℝ)| < a := abs_lt.mpr (hN m (by unfold m;omega))
  have hl : a ≤ (Z p q m:ℝ) := by
    unfold a m; exact_mod_cast Z_mono_iter hp hq (show 4 ≤ k+2 by omega) N
  have hc := hl.trans (le_abs_self _)
  rw [Z,Rat.cast_mul,abs_mul,Rat.cast_pow,abs_pow] at hc
  norm_num at hc
  have hb := (norm_bound (tri m-2)).1
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hb)] at hu
  exact not_lt.mpr (hc.trans (le_mul_of_one_le_left (abs_nonneg _) hb)) hu

theorem Z_test {p q : ℚ} (he : (p:ℝ) ≠ q*Hyper.S) :
    ∃ k : ℕ, 4 ≤ k ∧ 0 < Z p q k := by
  rcases lt_or_gt_of_ne he with h|h
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (cut_ev' (sub_neg.mpr h))
    let k := 2*(N+2)+1
    have ht : normF (tri k-2)*(cut p q k:ℝ) < 0 := hN k (by unfold k;omega)
    have hl : 0 < normF (tri k-2) := lt_of_lt_of_le zero_lt_one (norm_bound _).1
    have hc : (cut p q k:ℝ) < 0 := neg_of_mul_neg_right ht hl.le
    have hc' : cut p q k < 0 := by exact_mod_cast hc
    refine ⟨k,by unfold k;omega,?_⟩
    rw [Z,show (-1:ℚ)^k = -1 by unfold k;rw [pow_succ,pow_mul];norm_num]
    linarith
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (cut_ev (sub_pos.mpr h))
    let k := 2*(N+2)
    have ht : 0 < normF (tri k-2)*(cut p q k:ℝ) := hN k (by unfold k;omega)
    have hl : 0 < normF (tri k-2) := lt_of_lt_of_le zero_lt_one (norm_bound _).1
    have hc : 0 < (cut p q k:ℝ) := pos_of_mul_pos_right ht hl.le
    refine ⟨k,by unfold k;omega,?_⟩
    rw [Z,show (-1:ℚ)^k = 1 by unfold k;rw [pow_mul];norm_num,one_mul]
    exact_mod_cast hc

theorem erdos68_iff_tri :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∀ p : ℚ, 0 ≤ p → ∃ k : ℕ, 4 ≤ k ∧ 0 < Z p 1 k := by
  change Irrational Hyper.S ↔ _
  constructor
  · intro hi p _
    apply Z_test
    rw [Rat.cast_one,one_mul]
    exact (hi.ne_rat p).symm
  · rintro h ⟨p,hp⟩
    have hs : 0 ≤ Hyper.S := tsum_nonneg fun n => reci_nn n
    have hp' : 0 ≤ p := by exact_mod_cast (show 0 ≤ (p:ℝ) by rw [hp];exact hs)
    obtain ⟨k,hk,hz⟩ := h p hp'
    exact (Z_neg hp' (by norm_num : (0:ℚ) < 1) (by simpa using hp) hk).not_ge hz.le

end
#print axioms Z_neg
#print axioms Z_test
#print axioms erdos68_iff_tri
end E68.Part
