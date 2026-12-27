import VertRoot
namespace E68.Vert
open Finset PowerSeries E68.Differences
noncomputable section
set_option maxHeartbeats 1500000
variable {N b m x D l : ℕ} {a U : ℤ} {B c : Row} {u y : ℝ}

def gate (b N m x D : ℕ) (U : ℤ) (c B : Row) (u y : ℝ) :=
  resid m 0 * (mass (N+1) (sample b m x D c B) +
    mass N (rem (form m x) (delta m x D U) y) * ht b (re B)) +
  margin N b (form m x) u * |resid m 0 * (D-y)-U| * ht b (re B)

/-- 以原题有理假设为起点，全部用有限窗口和实际尾和检验。 -/
theorem actual (hm : 1 ≤ m) (hl : 0 < l)
    (hs : (l:ℝ)*(∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) = a)
    (hb : b ≤ N) (hB : B b = 0)
    (hf : mass N (form m x) ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : 0 < margin N b (form m x) u)
    (he : (l*W m:ℕ) * gate b N m x D U c B u y < margin N b (form m x) u) :
    (D:ℝ)*resid m 0*eval b B (resid m 0)+eval b c (resid m 0) = 0 := by
  obtain ⟨q,hq⟩ := Qres hm hs
  have hr := (res_le hm 0).1
  have hQ := Nat.mul_pos hl (Wpos m)
  refine (onRoot (U:=U) (y:=y) hQ hB hr hq ?_).2
  unfold gate at he
  rw [read N b m x D U c B] at he
  have hv := mul_le_mul_of_nonneg_left (Vbound hb hB hf hu hu' (delta m x D U) U c y)
    (mul_nonneg (Nat.cast_nonneg (l*W m)) hr.le)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hv,he]

#print axioms actual
end
end E68.Vert
