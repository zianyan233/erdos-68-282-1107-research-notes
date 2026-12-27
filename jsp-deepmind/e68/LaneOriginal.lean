import LaneSep
namespace E68.Lane
open Finset E68.Vert E68.Differences Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1550000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m x D b l : ℕ} {z : Row} {p : ℤ}

theorem lift_eval {Q : ℕ} {q : ℤ} {r : ℝ} (he : (q:ℝ) = Q*r) (P : Polynomial ℤ) :
    ∃ y : ℤ, (y:ℝ) = (Q:ℝ)^P.natDegree * plug r P := by
  refine ⟨∑ i ∈ range (P.natDegree+1), (Q:ℤ)^(P.natDegree-i) * P.coeff i * q^i,?_⟩
  have hv : plug r P = ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*r^i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
    apply sum_congr rfl
    intro i _
    rw [C_mul_X_pow_eq_monomial]
    simp [plug,eval₂_monomial]
  rw [hv,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  rw [he,mul_pow]
  have hh : (Q:ℝ)^(P.natDegree-i)*Q^i = Q^P.natDegree := by
    rw [←pow_add,Nat.sub_add_cancel (by simpa using hi)]
  linarith only [congrArg (fun w : ℝ => (P.coeff i:ℝ) * r^i * w) hh]

theorem from_mass {G : Ser} {y E : ℝ} (h : value G y) (he : ∀ N, mass N G ≤ E) :
    |y| ≤ E := by
  unfold value at h
  apply le_of_tendsto (h.tendsto_sum_nat.abs)
  filter_upwards with N
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ N)) (fun _ _ _ => abs_nonneg _)).trans (he N))

theorem obstruction (hm : 1 ≤ m) (hx : 1 < x) (hd : 1 ≤ D) (hl : 0 < l)
    (hr : (l:ℝ)*(∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) = p)
    (A : Deck ι) (hp : ∀ i, Bins.Paid m x D (A.j i)) (hz : ∀ n > b, z n = 0)
    (a : ι → ℤ) (hs : Sep b m x D A z a) {E : ℝ}
    (he : ∀ N, mass N (signal (form m x) D A z a) ≤ E)
    (ht : (↑(l*W m:ℕ):ℝ)^(projected b m x D A z a).natDegree * E < 1) :
    projected b m x D A z a ≠ 0 ∧ plug (resid m 0) (projected b m x D A z a) = 0 := by
  obtain ⟨q,hq⟩ := Qres hm hr
  let P := projected b m x D A z a
  obtain ⟨y,hy⟩ := lift_eval hq P
  have hu := from_mass (read_actual hm hx hd A hp hz a) he
  have hn : 0 < (↑(l*W m:ℕ):ℝ)^P.natDegree := by
    have := Wpos m;positivity
  have ho : |(y:ℝ)| < 1 := by
    rw [hy,abs_mul,abs_of_pos hn]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hn.le) ht
  rw [force ho,Int.cast_zero,eq_comm] at hy
  exact ⟨nonzero hs,(mul_eq_zero.mp hy).resolve_left hn.ne'⟩

#print axioms lift_eval
#print axioms from_mass
#print axioms obstruction
end
end E68.Lane
