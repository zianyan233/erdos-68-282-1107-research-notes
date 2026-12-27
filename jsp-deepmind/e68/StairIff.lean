import StairBuild

namespace E68.Stair
open E68.Quad E68.Differences E68.Hyper Filter
noncomputable section
set_option maxHeartbeats 950000

theorem bridge {m b u : ℕ} (hm : 200 ≤ m) (he : b*W m = d m*u) :
    ∃ z : ℤ, (b:ℝ) * ((W m:ℝ)*S) = z + c m*u := by
  obtain ⟨z,hz⟩ := clear_initial (by omega : 1 ≤ m) b
  refine ⟨z,?_⟩
  rw [← mul_assoc,← Nat.cast_mul,hz,cTail,he,Nat.cast_mul]
  ring

theorem excludes {m b : ℕ} (hm : 200 ≤ m) (hh : HitAt m b) :
    ∀ w : ℤ, (b:ℝ) * ((W m:ℝ)*S) ≠ w := by
  obtain ⟨u,z,h,he,_,y,hp,hy⟩ := hh
  obtain ⟨v,hv⟩ := bridge hm he
  obtain ⟨h1,h2⟩ := sound hp hm hy
  intro w hw
  have ht : 0 < (w:ℝ) - v - z := by linarith
  have hs : (w:ℝ) - v - z < 1 := by linarith
  have h3 : 0 < w-v-z := by exact_mod_cast ht
  have h4 : w-v-z < 1 := by exact_mod_cast hs
  omega

theorem close {m : ℕ} (hm : 200 ≤ m) (hs : ¬ Hit m) {j : ℕ} (hj : 2^j ≤ 2*jump m) :
    ∃ z : ℤ, |(2:ℝ)^j * ((W m:ℝ)*S) - z| < 1/5 := by
  have hd : d m ∣ 2^j*W m :=
    dvd_mul_of_dvd_right (paid (by omega : 2 ≤ m) le_rfl) _
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := bridge hm hu
  rw [Nat.cast_pow,Nat.cast_ofNat] at hv
  have hp := cpos (by omega : 2 ≤ m)
  let t := ⌊c m*u⌋₊
  have ht : (t:ℝ) ≤ c m*u := Nat.floor_le (by positivity)
  have ht' : c m*u < (t:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : 1/8 < c m*u-t
  · have hx : 7/8 ≤ c m*u-t :=
      le_of_not_gt (fun h' => hs ⟨j,hj,realize hm hj hu h h'⟩)
    refine ⟨v+t+1,?_⟩
    rw [hv,abs_lt];push_cast;constructor <;> linarith
  · refine ⟨v+t,?_⟩
    rw [hv,abs_lt];push_cast;constructor <;> linarith

theorem single {m : ℕ} (hm : 200 ≤ m) (hs : ¬ Hit m) :
    ∃ z : ℤ, |(W m:ℝ)*S - z| < 1/5 := by
  have hx : 2^0 ≤ 2*jump m := by have := jump_le m; simp; omega
  simpa using close hm hs hx

theorem doubling {m : ℕ} (hm : 200 ≤ m) (hs : ¬ Hit m)
    {z : ℤ} (hz : |(W m:ℝ)*S - z| < 1/5)
    {j : ℕ} (hj : 2^j ≤ 2*jump m) :
    (2:ℝ)^j * |(W m:ℝ)*S - z| < 1/5 := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    obtain ⟨v,hv⟩ := close hm hs hj
    have hle : 2^j ≤ 2*jump m := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ j)).trans hj
    have he : |(2:ℝ)^j.succ * ((W m:ℝ)*S) - (↑((2:ℤ)^j.succ*z):ℝ)| < 2/5 := by
      push_cast
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j.succ),pow_succ]
      linarith only [ih hle]
    rw [← unique_round he hv, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j.succ)] at hv
    exact hv

theorem grow {m : ℕ} (hm : 200 ≤ m) (hs : ¬ Hit m) {z : ℤ}
    (hz : |(W m:ℝ)*S - z| < 1/5) :
    (jump m:ℝ) * |(W m:ℝ)*S - z| < 1/5 := by
  let t := Nat.log 2 (jump m)
  have ha : jump m < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hb : 2^(t+1) ≤ 2*jump m := by
    rw [_root_.pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by have := jump_le m; omega : jump m ≠ 0))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (jump m:ℝ) ≤ 2^(t+1) by exact_mod_cast ha.le) (abs_nonneg _)) (doubling hm hs hz hb)

theorem ofMiss (hs : ∀ᶠ m : ℕ in atTop, ¬ Hit m) : ∃ q : ℚ, (q:ℝ) = S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (eventually_ge_atTop 200))
  obtain ⟨z,hz⟩ := single (hN N le_rfl).2 (hN N le_rfl).1
  have hg : ∀ m ≥ N, ∃ w : ℤ, |(W m:ℝ)*S - w| < 1/5 ∧
      |(W N:ℝ)*S - z| ≤ |(W m:ℝ)*S - w| := by
    intro m hu
    induction m, hu using Nat.le_induction with
    | base => exact ⟨z,hz,le_rfl⟩
    | succ m hm ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      have he := grow (hN m hm).2 (hN m hm).1 hv
      refine ⟨(jump m:ℤ)*v,?_⟩
      have hp : (1:ℝ) ≤ jump m := by exact_mod_cast (le_trans (by omega : 1 ≤ m+1) (jump_le m))
      rw [W_next, Nat.cast_mul, mul_comm (W m:ℝ), Int.cast_mul, Int.cast_natCast,
        mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (jump m))]
      exact ⟨he,hv'.trans (le_mul_of_one_le_left (abs_nonneg _) hp)⟩
  have hval : (W N:ℝ)*S = z := by
    by_contra hn
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨t,ht⟩ := exists_nat_gt (1 / |(W N:ℝ)*S - z|)
    let m := N+t
    have hm : N ≤ m := by unfold m; omega
    have ht' : (t:ℝ) ≤ jump m := by
      exact_mod_cast (le_trans (by unfold m; omega : t ≤ m+1) (jump_le m))
    obtain ⟨v,hv,hv'⟩ := hg m hm
    have hlt := grow (hN m hm).2 (hN m hm).1 hv
    have hc := mul_le_mul ht' hv' hp.le (Nat.cast_nonneg (jump m))
    linarith only [hlt,hc,(div_lt_iff₀ hp).mp ht]
  refine ⟨(z:ℚ) / W N, ?_⟩
  have hp : 0 < (W N:ℝ) := by exact_mod_cast Wpos N
  push_cast
  rw [div_eq_iff hp.ne', mul_comm]
  exact hval.symm

theorem missRat (q : ℚ) (hq : (q:ℝ) = S) : ∀ᶠ m : ℕ in atTop, ¬ Hit m := by
  filter_upwards [eventually_ge_atTop q.den, eventually_ge_atTop 200] with m hmd hm
  rintro ⟨j,_,hh⟩
  obtain ⟨t,ht⟩ : q.den ∣ W m :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial q.den_pos hmd) _
  apply excludes hm hh (↑(2^j*t:ℕ)*q.num)
  rw [ht,←hq,Rat.cast_def]
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  push_cast
  field_simp

theorem erdos68_iff_stair :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∃ᶠ m : ℕ in atTop, Hit m := by
  change Irrational S ↔ ∃ᶠ m : ℕ in atTop, Hit m
  constructor
  · exact fun hi hs => hi (ofMiss hs)
  · rintro h ⟨q,hq⟩
    exact h (missRat q hq)

end
#print axioms excludes
#print axioms ofMiss
#print axioms missRat
#print axioms erdos68_iff_stair
end E68.Stair
