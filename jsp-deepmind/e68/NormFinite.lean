import NormBox
import Mathlib.Tactic.Linarith

namespace E68.Normalize
open Polynomial
set_option maxHeartbeats 1150000

-- 用同一常数给高度作上界，在上端额外获得 H 阶退让。
theorem ht.shorten {P : ℤ[X]} {R s : ℤ} {d h L : ℕ} (hP : ht P R)
    (hd : P.natDegree + h ≤ d) (hdL : d ≤ L) (hs : 1 ≤ s) (j : ℕ) :
    s ^ h * |(taylor s P).coeff j| ≤ R * 4 ^ L * s ^ d := by
  have hs0 : 0 ≤ s := by omega
  have hn := hP.nn
  calc
    _ ≤ s ^ h * (R * 4 ^ P.natDegree * s ^ P.natDegree) :=
      mul_le_mul_of_nonneg_left ((hP.shift le_rfl hs) j) (by positivity)
    _ = R * 4 ^ P.natDegree * s ^ (P.natDegree + h) := by rw [pow_add];ring
    _ ≤ _ := by gcongr <;> omega

theorem height_upper {A F u v s L R a b : ℤ} {D H B m t : ℕ}
    (hs : 1 ≤ s) (hL : 1 ≤ L) (hR : 0 ≤ R)
    (hu : |u| ≤ L * s ^ m) (hv : |v| ≤ L * s ^ m)
    (hb : |b| ≤ s ^ B)
    (ha : s ^ (D+H) * |a * v ^ t - b * u ^ t| ≤ s ^ B * |v| ^ t)
    (hA : |A| ≤ R * s ^ (t*m + D)) (hF : s ^ H * |F| ≤ R * s ^ (t*m)) :
    s ^ H * (|a * v ^ t - b * u ^ t| * |A| + |b| * |u| ^ t * |F|) ≤
      2 * R * L ^ t * s ^ B * (s ^ (t*m) * s ^ (t*m)) := by
  have hs0 : 0 ≤ s := by omega
  have hl0 : 0 ≤ L := by omega
  rw [mul_add, two_mul,add_mul,add_mul,add_mul]
  apply add_le_add
  · calc
      _ ≤ s ^ H * (|a * v ^ t - b * u ^ t| * (R * s ^ (t*m + D))) := by gcongr
      _ = s ^ (D+H) * |a * v ^ t - b * u ^ t| * (R * s ^ (t*m)) := by
        rw [pow_add,pow_add];ring
      _ ≤ (s ^ B * |v| ^ t) * (R * s ^ (t*m)) := by gcongr
      _ ≤ (s ^ B * (L * s ^ m) ^ t) * (R * s ^ (t*m)) := by gcongr
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm m t];ring
  · calc
      _ = |b| * |u| ^ t * (s ^ H * |F|) := by ring
      _ ≤ s ^ B * (L * s ^ m) ^ t * (R * s ^ (t*m)) := by gcongr
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm m t];ring

theorem height_cancel {u v s L R : ℤ} {B H J m t : ℕ}
    (hs : 1 ≤ s) (hL : 1 ≤ L)
    (hlu : s ^ m ≤ L * |u|) (hlv : s ^ m ≤ L * |v|)
    (he : s ^ H * (|u| * |v|) ^ (t - J) ≤
      2 * R * L ^ t * s ^ B * (s ^ (t*m) * s ^ (t*m))) :
    s ^ H ≤ 2 * R * (L ^ 3) ^ t * s ^ (B + 2*m*J) := by
  have hs0 : 0 < s := by omega
  have hl0 : 0 < L := by omega
  have low : s ^ (t*m) * s ^ (t*m) ≤
      (|u| * |v|) ^ (t-J) * ((L^2)^t * s ^ (2*m*J)) := by
    calc
      _ = (s ^ m * s ^ m) ^ t := by rw [mul_pow,← pow_mul,Nat.mul_comm m t]
      _ ≤ (s ^ m * s ^ m) ^ (t-J+J) := by gcongr <;> first | exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) (one_le_pow₀ hs) | omega
      _ = (s ^ m * s ^ m) ^ (t-J) * s ^ (2*m*J) := by
        rw [pow_add, pow_mul, Nat.mul_comm 2 m, pow_mul, sq]
      _ ≤ (L * |u| * (L * |v|)) ^ (t-J) * s ^ (2*m*J) := by gcongr
      _ = (|u| * |v|) ^ (t-J) * ((L^2)^(t-J) * s ^ (2*m*J)) := by
        rw [show L * |u| * (L * |v|) = (|u| * |v|) * L^2 by ring,mul_pow,mul_assoc]
      _ ≤ _ := by gcongr <;> first | exact one_le_pow₀ hL | omega
  apply le_of_mul_le_mul_right _ (show 0 < s ^ (t*m) * s ^ (t*m) by positivity)
  calc
    _ ≤ s ^ H * ((|u| * |v|) ^ (t-J) * ((L^2)^t * s ^ (2*m*J))) := by gcongr
    _ = s ^ H * (|u| * |v|) ^ (t-J) * ((L^2)^t * s ^ (2*m*J)) := by ring
    _ ≤ 2 * R * L ^ t * s ^ B * (s ^ (t*m) * s ^ (t*m)) * ((L^2)^t * s ^ (2*m*J)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [pow_add,show L ^ 3 = L * L ^ 2 by ring,mul_pow];ring

#print axioms height_upper
#print axioms height_cancel
end E68.Normalize
