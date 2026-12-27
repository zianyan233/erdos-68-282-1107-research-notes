import Orbit

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair E68.Hyper
noncomputable section
set_option maxHeartbeats 1300000

def ψ (i : ℕ) : ℝ := (1+c i)/(d i:ℝ)

theorem psi_succ {i : ℕ} (hi : 2 ≤ i) : ψ (i+1) = c i/(d i:ℝ) := by
  rw [ψ,← transfer hi]
  have h1 := dr hi
  have h2 := dr (by omega : 2 ≤ i+1)
  field_simp

theorem step {i : ℕ} (hi : 2 ≤ i) (x : ℕ) :
    (x:ℝ)*ψ i - tick i x*ψ (i+1) - ↑(x / d i:ℕ) =
    (1 - i*c i)*(↑(x % d i:ℕ)/(d i:ℝ)) := by
  rw [psi_succ hi,ψ,tick,Nat.cast_add,Nat.cast_mul]
  have h1 := dr hi
  have h2 : (↑(x % d i:ℕ):ℝ) + (d i:ℝ)*↑(x / d i:ℕ) = x := by
    exact_mod_cast Nat.mod_add_div x (d i)
  field_simp
  linarith only [h2]

theorem step_cap {i : ℕ} (hi : 100 ≤ i) (x : ℕ) :
    0 ≤ (x:ℝ)*ψ i - tick i x*ψ (i+1) - ↑(x / d i:ℕ) ∧
    (x:ℝ)*ψ i - tick i x*ψ (i+1) - ↑(x / d i:ℕ) ≤ 4/((i:ℝ)-1) - 4/(i:ℝ) := by
  rw [step (by omega)]
  have hp : 0 < (1:ℝ)-i*c i := sub_pos.mpr (cHigh hi)
  have h0 : (100:ℝ) ≤ i := by exact_mod_cast hi
  have h1 : 0 < (i:ℝ)-1 := by linarith
  have h2 : (↑(x % d i:ℕ):ℝ)/(d i:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (dr (by omega)),one_mul]
    exact_mod_cast (Nat.mod_lt x (dpos (by omega : 2 ≤ i))).le
  obtain ⟨ha,hb⟩ := w_bound hi
  refine ⟨by positivity,?_⟩
  apply le_trans (mul_le_of_le_one_right hp.le h2)
  calc
    _ = weight i * ((i:ℝ)+1) := by rw [weight,div_mul_cancel₀ _ (by positivity)]
    _ ≤ weight i * ((i:ℝ)+10) := mul_le_mul_of_nonneg_left (by linarith) ha
    _ ≤ _ := hb.trans (by field_simp; linarith)

theorem total {i : ℕ} (hi : 100 ≤ i) (x t : ℕ) :
    ∃ z : ℕ, 0 ≤ (x:ℝ)*ψ i - go i x t*ψ (i+t) - z ∧
    (x:ℝ)*ψ i - go i x t*ψ (i+t) - z ≤ 4/((i:ℝ)-1)-4/((↑(i+t:ℕ):ℝ)-1) := by
  induction t with
  | zero => exact ⟨0, by simp [go]⟩
  | succ t ih =>
    obtain ⟨z,h1,h2⟩ := ih
    obtain ⟨h3,h4⟩ := step_cap (by omega : 100 ≤ i+t) (go i x t)
    refine ⟨z+go i x t / d (i+t),?_⟩
    rw [go,Nat.cast_add,show i+(t+1)=i+t+1 by omega,
      Nat.cast_add (i+t) 1,Nat.cast_one,add_sub_cancel_right]
    constructor <;> linarith

theorem terminal {i x : ℕ} (hi : 100 ≤ i) (hx : 0 < x) (hl : x < d i) :
    0 < (x:ℝ)*ψ i - (x:ℝ)/d i ∧ (x:ℝ)*ψ i - (x:ℝ)/d i < 4/((i:ℝ)-1) := by
  have h1 : (100:ℝ) ≤ i := by exact_mod_cast hi
  have h2 : 0 < (i:ℝ)-1 := by linarith
  rw [ψ,show (x:ℝ)*((1+c i)/d i) - x/d i = c i * (x/d i) by ring]
  have ha := cpos (by omega : 2 ≤ i)
  have hb : c i < 1/(i:ℝ) := (lt_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact cHigh hi)
  have hc : (x:ℝ)/d i < 1 := by
    rw [div_lt_iff₀ (dr (by omega)),one_mul]
    exact_mod_cast hl
  have hd := dr (by omega : 2 ≤ i)
  refine ⟨by positivity, (mul_lt_of_lt_one_right ha hc).trans (hb.trans ?_)⟩
  field_simp
  linarith

theorem tail {i x t : ℕ} (hi : 100 ≤ i) (hx : 0 < x) (hl : go i x t < d (i+t)) :
    ∃ z : ℕ, 0 < (x:ℝ)*ψ i - z - (go i x t:ℝ)/d (i+t) ∧
    (x:ℝ)*ψ i - z - (go i x t:ℝ)/d (i+t) < 4/((i:ℝ)-1) := by
  obtain ⟨z,ha,hb⟩ := total hi x t
  obtain ⟨hc,hd⟩ := terminal (by omega)
    (hx.trans_le (bounds _ _ _ (by omega)).1) hl
  exact ⟨z,by linarith,by linarith⟩

def finalV (i b : ℕ) := go i (b*W i) (fuel i)
def result (i b : ℕ) : ℝ := (finalV i b:ℝ)/d (i+fuel i)

theorem error {i b : ℕ} (hi : 200 ≤ i) (hb : 0 < b) (hh : b ≤ 2*jump i) :
    ∃ z : ℤ, 0 < (b:ℝ)*((W i:ℝ)*S) - z - result i b ∧
    (b:ℝ)*((W i:ℝ)*S) - z - result i b < 4/((i:ℝ)-1) := by
  obtain ⟨u,hu⟩ : d i ∣ b*W i :=
    dvd_mul_of_dvd_right (paid (by omega : 2 ≤ i) le_rfl) _
  obtain ⟨v,hv⟩ := bridge hi hu
  obtain ⟨z,h1,h2⟩ := tail (by omega : 100 ≤ i) (Nat.mul_pos hb (Wpos i)) (final_lt hi hh)
  have he : (↑(b*W i:ℕ):ℝ)*ψ i = u+c i*u := by
    have hp := dr (by omega : 2 ≤ i)
    rw [hu,Nat.cast_mul,ψ]
    field_simp
  rw [he] at h1 h2
  refine ⟨v+z-u,?_⟩
  rw [hv,result,finalV,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
  constructor <;> linarith only [h1,h2]

end
#print axioms step
#print axioms total
#print axioms tail
#print axioms error
end E68.Orbit
