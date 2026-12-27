import FiberScale
namespace E68.Fiber
open Nat E68.Mixed
set_option maxHeartbeats 1850000

theorem clash {D t : ℕ} (ht : 100000 ≤ t) (hd : 0 < D) (he : D ≤ t^(270000*t^200)) :
    ¬ (t^110).factorial ^ (1785*t^90) ∣ D ∨ ¬ (t^199).factorial ^ (995*t^1) ∣ D := by
  by_contra! h
  have ht0 : 0 < t := by omega
  have a : Budget D (t^110) ((t^110).factorial^(1785*t^90)) 1 :=
    ⟨_,h.1,smoothPow,by rw [mul_one]⟩
  have s := close hd (extend hd a (Nat.pow_le_pow_right ht0 (by decide : 110 ≤ 199))
    h.2 (room ht))
  rw [one_mul] at s
  have hh : (t^112).factorial ^ (1000*t^88) ≤ t^(112000*t^200) := by
    apply (Nat.pow_le_pow_left (Nat.factorial_le_pow _) _).trans
    rw [←pow_mul,←pow_mul]
    exact le_of_eq (by congr 1;ring)
  apply (not_lt.mpr s)
  apply lt_of_le_of_lt (Nat.mul_le_mul he hh)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (factor_floor ht (by decide : 108 ≤ 197)) _)
    (Nat.pow_le_pow_left (factor_floor ht (le_refl 197)) _))
  rw [←pow_add,←pow_mul,←pow_mul,←pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  ring_nf
  have ht' : 0 < t^200 := by positivity
  omega

def cut (t : ℕ) := t^(266667*t^200)

theorem miss_at {D t : ℕ} (ht : 100000 ≤ t) (hd : cut t ≤ D) (he : D ≤ t^(270000*t^200)) :
    ∃ n r : ℕ, 2 ≤ n ∧ 0 < r ∧ ¬ n.factorial ^ r ∣ D ∧
    ((n+r-1).factorial ^ r)^4 ≤ D^3 := by
  have ht0 : 0 < t := by omega
  have hx : 0 < D := lt_of_lt_of_le (by unfold cut;positivity) hd
  have hu : (t^(200000*t^200))^4 ≤ D^3 := by
    apply le_trans _ (Nat.pow_le_pow_left hd 3)
    rw [cut,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right ht0 (by omega)
  rcases clash ht hx he with h|h
  · refine ⟨t^110,1785*t^90,?_,by positivity,h,?_⟩
    · exact le_trans (show 2 ≤ t by omega) (Nat.le_self_pow (by decide) _)
    exact (Nat.pow_le_pow_left (up (v:=108) (e:=90) (c:=1785) ht
      (by decide) (by decide) (by decide) (by decide)) 4).trans hu
  · refine ⟨t^199,995*t^1,?_,by positivity,h,?_⟩
    · exact le_trans (show 2 ≤ t by omega) (Nat.le_self_pow (by decide) _)
    exact (Nat.pow_le_pow_left (up (v:=197) (e:=1) (c:=995) ht
      (by decide) (by decide) (by decide) (by decide)) 4).trans hu

#print axioms clash
#print axioms miss_at
end E68.Fiber
