import OrbitTail

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair E68.Hyper Filter
set_option maxHeartbeats 1050000

def Event (i b : ℕ) : Prop :=
  finalV i b * (i-1) + 4*d (i+fuel i) ≤ (i-1)*d (i+fuel i)

def Test (i : ℕ) : Prop := ∃ j : ℕ, 2^j ≤ 2*jump i ∧ Event i (2^j)

theorem event_iff {i : ℕ} (hi : 200 ≤ i) (b : ℕ) :
    Event i b ↔ result i b + 4/((i:ℝ)-1) ≤ 1 := by
  have h0 : (200:ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 0 < (i:ℝ)-1 := by linarith
  have hd := dr (by omega : 2 ≤ i+fuel i)
  rw [result,Event,← Nat.cast_le (α:=ℝ)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ i)]
  field_simp

theorem noInt {i b : ℕ} (hi : 200 ≤ i) (hb : 0 < b) (hh : b ≤ 2*jump i)
    (he : Event i b) : ∀ w : ℤ, (b:ℝ)*((W i:ℝ)*S) ≠ w := by
  obtain ⟨z,h1,h2⟩ := error hi hb hh
  have h3 := (event_iff hi b).mp he
  have h4 : 0 ≤ result i b := by unfold result; positivity
  intro w hw
  have h5 : 0 < (w:ℝ)-z := by linarith
  have h6 : (w:ℝ)-z < 1 := by linarith
  have h7 : 0 < w-z := by exact_mod_cast h5
  have h8 : w-z < 1 := by exact_mod_cast h6
  omega

theorem ofChain {i b : ℕ} (hi : 200 ≤ i) (hb : 0 < b) (hh : b ≤ 2*jump i)
    (ht : HitAt i b) : Event i b := by
  obtain ⟨u,z,h,he,_,y,hp,hy⟩ := ht
  obtain ⟨v,hv⟩ := bridge hi he
  obtain ⟨h1,h2⟩ := debtCap hp (by omega)
  have h3 : (200:ℝ) ≤ i := by exact_mod_cast hi
  have h4 := cHigh (by omega : 100 ≤ i)
  have h5 := cpos (by omega : 2 ≤ i)
  have h6 := cLow (by omega : 5 ≤ i)
  have ha : (i:ℝ) ≤ 10*y := by exact_mod_cast hy.1
  have hx : (10:ℝ)*y ≤ 9*i := by exact_mod_cast hy.2
  have hm : 10*(4/(i:ℝ)+1/20) < 1/((i:ℝ)+1)*i := by
    field_simp
    nlinarith
  have hl : 1/20 < c i*u-z := by
    linarith only [h2,hm,mul_le_mul_of_nonneg_left ha h5.le,
      mul_le_mul_of_nonneg_right h6.le (Nat.cast_nonneg (α:=ℝ) i)]
  have hr : c i*u-z < 9/10 := by
    linarith only [h1,h4,mul_le_mul_of_nonneg_left hx h5.le]
  obtain ⟨w,hw,hw'⟩ := error hi hb hh
  have hc : 4/((i:ℝ)-1) < 1/20 := by
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < i-1)];linarith
  have hd : result i b < 1 := by
    rw [result,div_lt_iff₀ (dr (by omega)),one_mul,finalV]
    exact_mod_cast final_lt hi hh
  rw [event_iff hi]
  by_contra! hn
  have hu : 0 < (v:ℝ)+z-w := by linarith only [hv,hw,hn,hr,hc]
  have hu' : (v:ℝ)+z-w < 1 := by linarith only [hv,hw',hl,hc,hd]
  have hg : 0 < v+z-w := by exact_mod_cast hu
  have hg' : v+z-w < 1 := by exact_mod_cast hu'
  omega

theorem rat_miss (q : ℚ) (hq : (q:ℝ) = S) : ∀ᶠ i : ℕ in atTop, ¬ Test i := by
  filter_upwards [eventually_ge_atTop q.den, eventually_ge_atTop 200] with i hid hi
  rintro ⟨j,hj,hh⟩
  obtain ⟨t,ht⟩ : q.den ∣ W i :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial q.den_pos hid) _
  apply noInt hi (by positivity) hj hh (↑(2^j*t:ℕ)*q.num)
  rw [ht,←hq,Rat.cast_def]
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  push_cast
  field_simp

theorem erdos68_iff_orbit :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∃ᶠ i : ℕ in atTop, Test i := by
  constructor
  · intro hi
    apply ((erdos68_iff_stair.mp hi).and_eventually (eventually_ge_atTop 200)).mono
    rintro i ⟨⟨j,hj,hh⟩,hi⟩
    exact ⟨j,hj,ofChain hi (by positivity) hj hh⟩
  · rintro h ⟨q,hq⟩
    exact h (rat_miss q hq)

#print axioms noInt
#print axioms ofChain
#print axioms rat_miss
#print axioms erdos68_iff_orbit
end E68.Orbit
