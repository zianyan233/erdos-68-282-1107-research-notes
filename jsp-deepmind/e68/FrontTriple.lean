import FrontPoly
import Mathlib.Tactic.FieldSimp

namespace E68.Front
noncomputable section
set_option maxHeartbeats 1350000

def point (X : ℝ) (s t : ℕ) : ℝ := X / (s.factorial:ℝ)^t

theorem cross_aux {X a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (l g : ℕ) :
    X/a^(l+g+g) * (X/(a*u*v)^l) * v^(l+g) =
      (u*v)^g * u^(l+g) * (X/(a*u)^(l+g))^2 := by
  simp only [pow_add,mul_pow]
  field_simp

theorem cross (X : ℝ) {s h t g : ℕ} (hh : h ≤ s) (hg : g ≤ t) :
    point X (s-h) (t+g) * point X (s+h) (t-g) * (v s h:ℝ)^t =
      (↑((u s h * v s h)^g:ℤ):ℝ) * (u s h:ℝ)^t * (point X s t)^2 := by
  obtain ⟨hu,hv⟩ := uv_pos hh
  have hm : ((s-h).factorial:ℝ) * u s h = (s.factorial:ℝ) := by exact_mod_cast left_mul hh
  have hn : (s.factorial:ℝ) * v s h = ((s+h).factorial:ℝ) := by exact_mod_cast right_mul s h
  have he := cross_aux (X := X) (show 0 < ((s-h).factorial:ℝ) by
    exact_mod_cast Nat.factorial_pos _) (show 0 < (u s h:ℝ) by exact_mod_cast hu)
    (show 0 < (v s h:ℝ) by exact_mod_cast hv) (t-g) g
  rw [Nat.sub_add_cancel hg,hm,hn] at he
  simp only [point,Int.cast_pow,Int.cast_mul]
  exact he

def H (s t : ℕ) := (s:ℤ)^(t/100+1)
theorem h8 {s : ℕ} (hs : 8 ≤ s) (t : ℕ) : 8 ≤ H s t := by
  have hs' : 8 ≤ (s:ℤ) := by exact_mod_cast hs
  exact hs'.trans (le_self_pow₀ (by omega : 1 ≤ (s:ℤ)) (by omega : t/100+1 ≠ 0))

theorem uv_bound {s h : ℕ} (hs : 2 ≤ s) (hh : h ≤ s) :
    u s h * v s h ≤ (s:ℤ)^(3*h) := by
  induction h with
  | zero => simp [u,v,U,V]
  | succ h ih =>
    have he : u s (h+1) = u s h * ((s:ℤ)-h) := by simp [u,U]
    have hf : v s (h+1) = v s h * ((s:ℤ)+(h+1)) := by simp [v,V]
    have hh' : h ≤ s := by omega
    obtain ⟨hu,hv⟩ := uv_pos hh'
    rw [he,hf,Nat.mul_add,Nat.mul_one,pow_add,mul_mul_mul_comm]
    have hn : (s:ℤ)+(h+1) ≤ (s:ℤ)^2 := by
      have hs' : 2 ≤ (s:ℤ) := by exact_mod_cast hs
      nlinarith [show (h:ℤ)+1 ≤ s by omega]
    rw [show (s:ℤ)^3 = s*s^2 by ring]
    have hm : 0 ≤ (s:ℤ)-h := by omega
    exact mul_le_mul (ih hh') (mul_le_mul (by omega) hn (by positivity) (by positivity))
      (by positivity) (by positivity)

theorem cost {s h t g : ℕ} (hs : 8 ≤ s) (hh : h ≤ s)
    (ht : 1000 ≤ t) (hg : 300*h*g ≤ t) :
    4*(u s h * v s h)^g * H s t ^ 4 ≤ (s:ℤ)^(t/4+1) := by
  have hH := h8 hs t
  have hs1 : 1 ≤ (s:ℤ) := by omega
  have hh1 : 0 ≤ H s t := by omega
  obtain ⟨hu,hv⟩ := uv_pos hh
  have hb : (u s h * v s h)^g ≤ H s t := by
    refine (pow_le_pow_left₀ (by positivity) (uv_bound (by omega : 2 ≤ s) hh) g).trans ?_
    rw [← pow_mul,H]
    apply pow_le_pow_right₀ hs1
    have hgg : 100*(3*h*g) ≤ t := by nlinarith only [hg]
    omega
  calc
    _ ≤ H s t * H s t * H s t ^ 4 := by gcongr;omega
    _ = H s t ^ 6 := by ring
    _ ≤ _ := by rw [H,←pow_mul];exact pow_le_pow_right₀ hs1 (by omega)

end
#print axioms cross
#print axioms cost
end E68.Front
