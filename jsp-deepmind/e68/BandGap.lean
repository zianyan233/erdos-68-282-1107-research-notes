import BandRate

namespace E68.Bands
open E68.Differences
noncomputable section
set_option maxHeartbeats 850000

def guardSize (n d : ℕ) := budget n d * scale (n+d) (d+1)

theorem nearest (z : ℤ) {x : ℝ} (hx : 2*x ≤ 1) : x ≤ |x + z| := by
  rcases le_or_gt 0 z with h|h
  · refine le_trans ?_ (le_abs_self _)
    have hp : (0:ℝ) ≤ z := by exact_mod_cast h
    linarith
  · refine le_trans ?_ (neg_le_abs _)
    have hm : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith

/-- 不用 e 的无理性定理：有限阶的归一化完全单调性足以给出提升分离。 -/
theorem separation {n d a : ℕ} (hn : 1 ≤ n)
    (ha : 4*a ≤ scale (n+d) d) (v : ℤ) :
    (a:ℝ) ≤ (guardSize n d:ℝ)*|(v:ℝ)+a*r 1 n| := by
  obtain ⟨B,C,he,hb⟩ := integral n d hn
  have hh : (4:ℝ)*a ≤ ↑(scale (n+d) d) := by exact_mod_cast ha
  have hs : 2*((a:ℝ)*I n d) ≤ 1 := by
    linarith only [upper n d,mul_le_mul_of_nonneg_right hh (I_pos n d).le]
  have hx := nearest (B*v-a*C) hs
  have hv : (a:ℝ)*I n d + ↑(B*v-a*C:ℤ) = B*((v:ℝ)+a*r 1 n) := by
    push_cast;rw [he];ring
  rw [hv,abs_mul] at hx
  have hb' : |(B:ℝ)| ≤ (budget n d:ℝ) := by exact_mod_cast hb
  unfold guardSize
  rw [Nat.cast_mul]
  calc
    (a:ℝ) ≤ a * ((scale (n+d) (d+1):ℝ) * I n d) :=
      le_mul_of_one_le_right (by positivity) (lower n d)
    _ = (scale (n+d) (d+1):ℝ) * (a * I n d) := by ring
    _ ≤ (scale (n+d) (d+1):ℝ) * ((budget n d:ℝ)*|(v:ℝ)+a*r 1 n|) :=
      mul_le_mul_of_nonneg_left
        (hx.trans (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))) (by positivity)
    _ = _ := by ring

theorem edge {H b : ℕ} (_hb : 1 ≤ b) (hle : b ≤ H)
    {w : ℤ} (hw : |w| ≤ (H:ℤ)) (i : ℕ) :
    |(w:ℝ)+b*r 1 i| ≤ 3*H := by
  have h1 : (b:ℝ) ≤ H := by exact_mod_cast hle
  have h2 : |(w:ℝ)| ≤ H := by exact_mod_cast hw
  have h3 := r_bound (by decide : 1 ≤ 1) i
  have h4 : 0 < r 1 i := r_posdif (by decide : 1 ≤ 1) 0 i
  have h5 : r 1 i ≤ 2 := by
    simp only [pow_one] at h3
    have hx : 1/((i:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*r 1 i)]
  linarith only [h2, mul_le_mul h1 h5 h4.le (by positivity)]

theorem cannot_move {n d t H a b : ℕ} {v w : ℤ} (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hle : b ≤ H) (hw : |w| ≤ (H:ℤ))
    (hsmall : 4*a ≤ scale (n+d) d)
    (hbig : guardSize n d * (3*H) < scale n t)
    (he : (b:ℝ)*scale n t*(v+a*r 1 n) = a*(w+b*r 1 (n+t))) : False := by
  have ht : (guardSize n d:ℝ) * (3*H) < ↑(scale n t) := by exact_mod_cast hbig
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hm := congrArg abs he
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*scale n t),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (a:ℝ))] at hm
  have hl : (scale n t:ℝ)*a ≤ (guardSize n d:ℝ)*(a*(3*H)) := by
    calc
      _ ≤ (b:ℝ)*scale n t*((guardSize n d:ℝ)*|(v:ℝ)+a*r 1 n|) :=
        mul_le_mul (le_mul_of_one_le_left (by positivity) hb') (separation hn hsmall v)
          (by positivity) (by positivity)
      _ = (guardSize n d:ℝ)*(a*|(w:ℝ)+b*r 1 (n+t)|) := by rw [← hm];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (edge hb hle hw (n+t)) (by positivity)) (by positivity)
  linarith only [hl,mul_lt_mul_of_pos_right ht ha']

end
#print axioms separation
#print axioms cannot_move
end E68.Bands
