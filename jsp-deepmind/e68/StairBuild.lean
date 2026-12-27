import StairPath

namespace E68.Stair
open E68.Quad E68.Differences
noncomputable section
set_option maxHeartbeats 1100000

theorem split {i : ℕ} (hi : 100 ≤ i) (z : ℕ) :
    ∃ v r : ℕ, z = v+r ∧ r*i ≤ z ∧ 0 ≤ c i*v-r ∧ c i*v-r < 1+c i := by
  have hp := cpos (by omega : 2 ≤ i)
  let a := 1+c i
  have ha : 0 < a := by unfold a;positivity
  let v := ⌈(z:ℝ)/a⌉₊
  have hv : v ≤ z := by
    apply Nat.ceil_le.mpr
    apply div_le_self (by positivity)
    unfold a;linarith
  let r := z-v
  have he : z = v+r := by unfold r;omega
  have he' : (z:ℝ) = v + (r:ℝ) := by exact_mod_cast he
  have hl : (z:ℝ) ≤ (v:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hu : ((v:ℝ)-1)*a < z :=
    (lt_div_iff₀ ha).mp (by
      have h : (v:ℝ) < z/a+1 := Nat.ceil_lt_add_one (by positivity)
      linarith)
  unfold a at hl hu
  have h1 : 0 ≤ c i*v-r := by linarith
  have h2 : c i*v-r < 1+c i := by linarith
  have h3 : (r:ℝ)*i ≤ z := by
    linarith only [mul_le_mul_of_nonneg_right (cHigh hi).le (Nat.cast_nonneg (α:=ℝ) v),
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) i),he',Nat.cast_nonneg (α:=ℝ) r]
  exact ⟨v,r,he,by exact_mod_cast h3,h1,h2⟩

theorem build {i z B : ℕ} (hi : 100 ≤ i) (hz : z < (i+1)^B) (u : ℕ) :
    ∃ h ≤ B, ∃ y, Chain i u z h y := by
  induction B generalizing i z u with
  | zero =>
    have : z = 0 := by simpa using hz
    subst z
    exact ⟨0,le_rfl,_,Chain.stop i u⟩
  | succ B ih =>
    obtain ⟨v,r,he,hcap,hl,hu⟩ := split (by omega : 100 ≤ i+1) z
    have hr : r < (i+1+1)^B := by
      rw [pow_succ] at hz
      exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (hcap.trans_lt hz))
        (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨h,hle,y,hy⟩ := ih (by omega : 100 ≤ i+1) hr v
    obtain ⟨h1,h2⟩ := child hy (by omega) hl hu
    rw [he]
    exact ⟨h+1,by omega,_,Chain.push u hy h1 h2⟩

def depthCap (i : ℕ) := 4*(i+1)^2

theorem budget {i b : ℕ} (hi : 200 ≤ i) (hb : b ≤ 2*jump i) :
    b*W i ≤ (i+1)^(depthCap i) := by
  have hp : 0 < W (i+1) := Wpos _
  have hl := square (i+1)
  have hx : W (i+1) ≤ (i+1).factorial^(i+1+3) :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hl
  calc
    _ ≤ 2*W (i+1) := by
      rw [W_next,mul_comm (W i),← mul_assoc]
      exact Nat.mul_le_mul_right _ hb
    _ ≤ (i+1)*((i+1)^(i+1))^(i+1+3) :=
      Nat.mul_le_mul (by omega) (hx.trans (Nat.pow_le_pow_left (Nat.factorial_le_pow _) _))
    _ = (i+1)^((i+1)*(i+1+3)+1) := by rw [← pow_mul,pow_succ',mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold depthCap;nlinarith)

def HitAt (i b : ℕ) := ∃ u z h : ℕ, b*W i = d i*u ∧ h ≤ depthCap i ∧
  ∃ y : ℚ, Chain i u z h y ∧ Center i y

def Hit (i : ℕ) := ∃ j : ℕ, 2^j ≤ 2*jump i ∧ HitAt i (2^j)

theorem realize {i b u : ℕ} (hi : 200 ≤ i) (hb : b ≤ 2*jump i)
    (he : b*W i = d i*u)
    (hc : 1/8 < c i*u-(⌊c i*u⌋₊:ℝ)) (hc' : c i*u-(⌊c i*u⌋₊:ℝ) < 7/8) :
    HitAt i b := by
  let z := ⌊c i*u⌋₊
  have hz : z < (i+1)^(depthCap i) := by
    have hu : u ≤ b*W i := by
      rw [he];exact Nat.le_mul_of_pos_left _ (dpos (by omega))
    have hp := cpos (by omega : 2 ≤ i)
    have hx : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have h1 : c i < 1 :=
      (le_mul_of_one_le_left hp.le hx).trans_lt (cHigh (by omega))
    have hl : (z:ℝ) ≤ u :=
      (Nat.floor_le (by positivity : 0 ≤ c i*u)).trans
        (mul_le_of_le_one_left (by positivity) h1.le)
    have h' : (z:ℝ) < u := by
      have hlt : (z:ℝ) < c i*u := by unfold z;linarith only [hc]
      exact hlt.trans_le (mul_le_of_le_one_left (by positivity) h1.le)
    exact lt_of_lt_of_le (by exact_mod_cast h' : z < u) (hu.trans (budget hi hb))
  obtain ⟨h,hle,y,hy⟩ := build (by omega : 100 ≤ i) hz u
  exact ⟨u,z,h,he,hle,y,hy,good hy hi hc hc'⟩

end
#print axioms build
#print axioms budget
#print axioms realize
end E68.Stair
