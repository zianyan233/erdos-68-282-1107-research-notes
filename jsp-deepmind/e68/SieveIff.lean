import SieveOriginal
namespace E68.Sieve
open E68.Phase Real
noncomputable section
set_option maxHeartbeats 1750000

theorem grow {m : ℕ} (r : ℝ) (h : r < m) : r < base m := by
  have h1 : (m:ℝ)+1 ≤ base m := by
    unfold base
    exact_mod_cast Nat.self_le_factorial (m+1)
  linarith

theorem positive_gap {u : ℝ} (hu : Irrational u) :
    ∃ d > (0:ℝ), ∀ z : ℤ, d ≤ |u-z| := by
  refine ⟨|u-round u|,abs_pos.mpr (sub_ne_zero.mpr (hu.ne_int _)),?_⟩
  intro z
  by_cases h : z=round u
  · rw [h]
  have h1 : (1:ℝ) ≤ |(z:ℝ)-round u| := by
    exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr h))
  linarith [abs_sub_le (z:ℝ) u (round u),abs_sub_comm u z,abs_sub_round u]

def fast (q : ℕ) : Prop :=
  ∃ c > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ (hm : 3 ≤ m), ∀ K ≥ m,
    test hm K q ≤ exp (-c*K)

theorem fly (hi : Irrational Hyper.S) {q : ℕ} (hq : 0 < q) : fast q := by
  obtain ⟨d,hd,hs⟩ := positive_gap (hi.natCast_mul hq.ne')
  let c := rate d / 2
  let v := min 1 (d/2)
  let L := lump |q*Hyper.S|
  have hc : 0 < c := by unfold c rate;positivity
  have hv : 0 < v := lt_min one_pos (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (q*2/v) (L/c))
  refine ⟨c,hc,N,fun m hm h K hK => ?_⟩
  have hw := grow _ ((max_lt_iff.mp hN).1.trans_le (Nat.cast_le.mpr hm))
  have hh : |((q:ℤ):ℝ)| * (2/base m) ≤ v := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),←mul_div_assoc,div_le_iff₀ (Apos h)]
    rw [div_lt_iff₀ hv] at hw
    linarith
  apply le_trans (miss h (by omega : 0<K) hd (q:=q) (by simpa [Hyper.S] using hs) hh)
  have hx : L ≤ exp (c*K) := by
    apply le_trans _ (add_one_le_exp _)
    have hd' := (max_lt_iff.mp hN).2.trans_le (Nat.cast_le.mpr (hm.trans hK))
    rw [div_lt_iff₀ hc] at hd'
    linarith
  rw [Int.cast_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left hx (exp_pos _).le)
  rw [←exp_add]
  exact le_of_eq (congrArg exp (by unfold c;ring))

theorem slow {q : ℕ} {p : ℤ} (hs : (q:ℝ)*Hyper.S=p) : ¬fast q := by
  rintro ⟨c,hc,N,ht⟩
  obtain ⟨r,hr⟩ := exists_nat_gt (10*π*q^2/c)
  let m := r+N+3
  have hm : 3 ≤ m := by unfold m;omega
  have ha := Apos hm
  have hb := grow _ (hr.trans_le (Nat.cast_le.mpr (by unfold m;omega : r ≤ m)))
  rw [div_lt_iff₀ hc] at hb
  have h := (hit (q:=(q:ℤ)) (p:=p) hm (by simpa [Hyper.S] using hs) m).trans
    (ht m (by unfold m;omega) hm m le_rfl)
  rw [Int.cast_natCast,exp_le_exp,←mul_div_assoc,div_le_iff₀ (by positivity)] at h
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 10*π*q^2 < base m^2*c := hb.trans_le (by
    gcongr
    nlinarith [base_large (show 2 ≤ m by omega)])
  nlinarith [mul_lt_mul_of_pos_right hl (by linarith : 0 < (m:ℝ)),
    mul_nonneg (show (0:ℝ) ≤ π*q^2 by positivity) (show 0 ≤ 4*(m:ℝ)-4 by linarith)]

theorem erdos68_iff_sieve :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∀ q : ℕ, 0 < q → fast q := by
  change Irrational Hyper.S ↔ _
  refine ⟨fun h _ hq => fly h hq,?_⟩
  rintro h ⟨u,hu⟩
  apply slow (q:=u.den) (p:=u.num) _ (h _ u.den_pos)
  rw [←hu,E68.Transfer.clear]

#print axioms fly
#print axioms slow
#print axioms erdos68_iff_sieve
end
end E68.Sieve
