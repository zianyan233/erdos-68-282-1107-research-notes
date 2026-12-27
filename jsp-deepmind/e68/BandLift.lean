import BandGap

namespace E68.Bands
open E68.Differences
noncomputable section
set_option maxHeartbeats 1050000

def Small (n P H : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ H ∧ ∃ v : ℤ, |v| ≤ H ∧ (P:ℤ) ∣ (a:ℤ)*U n - v

theorem offset {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ∃ j : ℕ, U (n+t) = scale n t * U n + j ∧ j+1 ≤ scale n t := by
  induction t with
  | zero => exact ⟨0,by simp [scale],by simp [scale]⟩
  | succ t ih =>
    obtain ⟨j,he,hj⟩ := ih
    refine ⟨(n+t+1)*j+1,?_,?_⟩
    · rw [show n+(t+1)=n+t+1 by omega,U_succ (by omega : 1 ≤ n+t),he,scale_succ]
      ring
    · rw [scale_succ]
      nlinarith only [Nat.mul_le_mul_left (n+t+1) hj, show 2 ≤ n+t+1 by omega]

theorem cross {H C j a b : ℕ} {v w : ℤ} (ha : a ≤ H) (hb : b ≤ H)
    (hv : |v| ≤ (H:ℤ)) (hw : |w| ≤ (H:ℤ)) (hj : j+1 ≤ C) :
    |(a:ℤ)*w - (b:ℤ)*C*v - (a:ℤ)*b*j| ≤ (↑(3*C*H^2 : ℕ):ℤ) := by
  have ha' : (a:ℤ) ≤ H := by exact_mod_cast ha
  have hb' : (b:ℤ) ≤ H := by exact_mod_cast hb
  have hj' : (j:ℤ) ≤ C := by exact_mod_cast (show j ≤ C by omega)
  have hc : (1:ℤ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_sub _ _) _).trans ?_
  simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  have h1 := mul_le_mul ha' hw (abs_nonneg _) (Int.natCast_nonneg _)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hb' (Int.natCast_nonneg C))
    hv (abs_nonneg _) (by positivity)
  have h3 := mul_le_mul (mul_le_mul ha' hb' (by positivity) (by positivity))
    hj' (by positivity) (by positivity)
  push_cast
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (H:ℤ)^2)]

theorem liftsCross {n t P H a b : ℕ} {v w : ℤ} (hn : 1 ≤ n)
    (ha : a ≤ H) (hb : b ≤ H) (hv : |v| ≤ (H:ℤ)) (hw : |w| ≤ (H:ℤ))
    (hp : 3*scale n t*H^2 < P)
    (hc : (P:ℤ) ∣ (b:ℤ)*scale n t*((a:ℤ)*U n - v) - (a:ℤ)*((b:ℤ)*U (n+t) - w)) :
    (b:ℝ)*scale n t*(v+a*r 1 n) = a*(w+b*r 1 (n+t)) := by
  obtain ⟨j,hj,hj'⟩ := offset hn t
  have hg : (P:ℤ) ∣ (a:ℤ)*w - (b:ℤ)*scale n t*v - (a:ℤ)*b*j := by
    have h := hc
    rw [hj] at h
    push_cast at h
    convert h using 1
    ring
  have h0 := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _)
    ((cross ha hb hv hw hj').trans_lt (show (↑(3*scale n t*H^2:ℕ):ℤ)<P by exact_mod_cast hp))
    ((dvd_abs _ _).mpr hg))
  have h0' : (a:ℝ)*w - (b:ℝ)*scale n t*v - (a:ℝ)*b*j = 0 := by exact_mod_cast h0
  have hm := move n t hn
  rw [hj] at hm
  push_cast at hm
  have hm' : r 1 (n+t) = (scale n t:ℝ)*r 1 n - j := by linarith only [hm]
  rw [hm']
  linarith only [h0']

theorem lifts {n t P H a b : ℕ} {v w : ℤ} (hn : 1 ≤ n)
    (ha : a ≤ H) (hb : b ≤ H) (hv : |v| ≤ (H:ℤ)) (hw : |w| ≤ (H:ℤ))
    (hp : 3*scale n t*H^2 < P)
    (hd : (P:ℤ) ∣ (a:ℤ)*U n - v) (hd' : (P:ℤ) ∣ (b:ℤ)*U (n+t) - w) :
    (b:ℝ)*scale n t*(v+a*r 1 n) = a*(w+b*r 1 (n+t)) := by
  apply liftsCross hn ha hb hv hw hp
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)

/-- 单对高度提升的有限排斥定理。P 可以换成两个区间模数的公因子。 -/
theorem apart {n d t H P : ℕ} (hn : 1 ≤ n)
    (hs : 4*H ≤ scale (n+d) d)
    (hl : guardSize n d * (3*H) < scale n t)
    (hp : 3*scale n t*H^2 < P) :
    ¬ (Small n P H ∧ Small (n+t) P H) := by
  rintro ⟨⟨a,ha,ha',v,hv,hd⟩,⟨b,hb,hb',w,hw,hd'⟩⟩
  exact cannot_move hn ha hb hb' hw ((Nat.mul_le_mul_left 4 ha').trans hs)
    hl (lifts hn ha' hb' hv hw hp hd hd')

end
#print axioms lifts
#print axioms apart
end E68.Bands
