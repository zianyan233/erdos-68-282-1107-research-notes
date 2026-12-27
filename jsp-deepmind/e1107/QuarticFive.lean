import QuadGap
import FlexArc

/-! 首个三次漏点 5：双四次首项，带共同乘子 t 的两个立方。
    本式不要求 5 在 Q(√-2) 分裂，不要求根 H 与 2、5、59 互素。 -/
namespace Erdos1107.Five
open Nat Filter Quadrature

lemma identity (u t : ℕ) :
    3^5*(118*u+31*t)^4 + 7^3*59^5*2^4*(u+67*t)^4 +
    5^6*7^3*(t*(354*u+26553*t)^3) + 5^3*7^4*(t*(354*u+9543*t)^3) =
    5*(77423*t+944*u)^4 := by ring

lemma rows {u t : ℕ} (hu : 0<u) (ht : 0<t) (hc : clean 3 944 t) :
    Flex.PositiveFour (5*(77423*t+944*u)^4) := by
  have cl (x : ℕ) : Full 3 (t*(354*u+x*t)^3) := by
    apply clean_term hc
    intro p hp hd he
    have h : p ∣ 118 := hp.dvd_of_dvd_pow (hd.trans (by decide : 944 ∣ 118^4))
    exact dvd_add (dvd_mul_of_dvd_left (h.trans (by decide : 118∣354)) _)
      (dvd_mul_of_dvd_right he _)
  have f (x n : ℕ) (h : 3≤n) : Full 3 (x^n) :=
    full_of_le_full _ _ h (full_pow _ _)
  refine ⟨_,_,_,_,?_,?_,?_,?_,?_,?_,?_,?_,identity u t⟩
  · positivity
  · positivity
  · positivity
  · positivity
  · exact full_mul (f _ _ (by decide)) (f _ _ (by decide))
  · exact full_mul (full_mul (full_mul (full_pow _ _) (f _ _ (by decide)))
      (f _ _ (by decide))) (f _ _ (by decide))
  · exact full_mul (full_mul (f _ _ (by decide)) (full_pow _ _)) (cl _)
  · exact full_mul (full_mul (full_pow _ _) (f _ _ (by decide))) (cl _)

theorem large {H : ℕ} (h : 77423*944^7<H) :
    Flex.PositiveFour (5*H^4) := by
  obtain ⟨t,u,ht,hu,hc,he⟩ := split_target (r:=3) (by decide : 0<944)
    (by decide : Coprime 77423 944) h
  rw [he]
  exact rows hu ht hc

theorem gap_lifts :
    ¬SumOfRPowerful 3 5 ∧ ∀ᶠ H : ℕ in atTop, SumOfRPowerful 3 (5*H^4) := by
  refine ⟨small_gap (by decide) (by decide),?_⟩
  filter_upwards [eventually_gt_atTop (77423*944^7)] with H h
  exact Flex.positive_goal (large h)

#print axioms identity
#print axioms rows
#print axioms large
#print axioms gap_lifts
end Erdos1107.Five
