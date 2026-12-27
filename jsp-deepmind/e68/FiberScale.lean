import FiberGap
import Mixed
/-! Z 的两个实际区间。阶乘初估沿用本目录 MixedScales 的降阶乘论证，
    现取更接近平方根和一次方的两尺度，无需单列昂贵假设。 -/
namespace E68.Fiber
open Nat E68.Mixed
set_option maxHeartbeats 1700000

theorem factor_floor {t v : ℕ} (ht : 100000 ≤ t) (hv : v ≤ 197) :
    t ^ (v*t^(v+2)) ≤ (t^(v+2)).factorial := by
  have ht0 : 0 < t := by omega
  let a := t^(v+1)
  let n := t^(v+2)
  have ha : 0 < a := Nat.pow_pos ht0
  have hna : n = a * t := pow_succ _ _
  have hn : a ≤ n := by rw [hna]; exact Nat.le_mul_of_pos_right _ ht0
  have h1 : v*n ≤ (v+1)*(n-a) := by
    rw [Nat.mul_sub_left_distrib]
    apply Nat.le_sub_of_add_le
    have h2 : (v+1)*a ≤ n := by
      rw [hna, mul_comm a]
      exact Nat.mul_le_mul_right a (by omega)
    nlinarith
  have h2 : a^(n-a) ≤ n.factorial := by
    have hd := Nat.pow_sub_le_descFactorial n (n-a)
    apply le_trans ((Nat.pow_le_pow_left (by omega : a ≤ n+1-(n-a)) _).trans hd)
    have hm := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hm.le
  refine (Nat.pow_le_pow_right ht0 h1).trans ?_
  rw [pow_mul]
  exact h2

private theorem baseUp {t v : ℕ} (ht : 100000 ≤ t) (hv : 108 ≤ v) :
    t^(v+2) + t^91 ≤ t^(v+3) := by
  have ht0 : 0 < t := by omega
  calc
    _ ≤ t^(v+2)+t^(v+2) :=
      Nat.add_le_add_left (Nat.pow_le_pow_right ht0 (by omega)) _
    _ = t^(v+2)*2 := by ring
    _ ≤ t^(v+2)*t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ t (v+2)).symm

private theorem factUp {t v : ℕ} (ht : 100000 ≤ t) (hv : 108 ≤ v) (hv' : v ≤ 197) :
    (t^(v+2)+t^91).factorial ≤ t ^ ((v+4)*t^(v+2)) := by
  have ht0 : 0 < t := by omega
  refine (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (baseUp ht hv) _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right ht0
  have h : (v+3)*t^91 ≤ t^(v+2) := by
    have h1 := Nat.mul_le_mul_right (t^91) (by omega : v+3 ≤ t)
    rw [← pow_succ'] at h1
    exact h1.trans (Nat.pow_le_pow_right ht0 (by omega))
  rw [Nat.mul_add]
  nlinarith

theorem up {t v c e : ℕ} (ht : 100000 ≤ t) (hv : 108 ≤ v) (hv' : v ≤ 197)
    (hb : (v+4)*c ≤ 200000) (he : v+2+e = 200) :
    ((t^(v+2)+c*t^e-1).factorial)^(c*t^e) ≤ t^(200000*t^200) := by
  have ht0 : 0 < t := by omega
  have h1 : c*t^e ≤ t^91 := by
    have hh : c ≤ t := by nlinarith
    apply (Nat.mul_le_mul_right _ hh).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right ht0 (by omega)
  have h2 := (Nat.factorial_le (by omega :
    t^(v+2)+c*t^e-1 ≤ t^(v+2)+t^91)).trans (factUp ht hv hv')
  apply (Nat.pow_le_pow_left h2 _).trans
  rw [← pow_mul,mul_mul_mul_comm (v+4) _ c,←pow_add,he]
  exact Nat.pow_le_pow_right ht0 (Nat.mul_le_mul_right _ hb)

theorem room {t : ℕ} (ht : 100000 ≤ t) :
    (995*t^1) * t^199 ≤ (1000*t^88) * safe (t^110) (t^112) := by
  have ht0 : 0 < t := by omega
  have h : log 2 (t^112)+1 ≤ t*112 := by
    apply (Nat.log_lt_iff_lt_pow (by decide) (by positivity : t^112 ≠ 0)).mpr
    rw [pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  have h1 := Nat.mul_le_mul_left (t^110) h
  rw [←mul_assoc,←pow_succ,show 110 + 1 = (111:ℕ) by decide] at h1
  have hh : 100000*t^111 ≤ t^112 := by
    rw [pow_succ t 111, mul_comm (t^111)]
    exact Nat.mul_le_mul_right _ ht
  have h2 : 995*t^112 ≤ 1000*safe (t^110) (t^112) := by
    unfold safe;omega
  have h3 := Nat.mul_le_mul_left (t^88) h2
  ring_nf at h3 ⊢
  exact h3

#print axioms up
#print axioms room
end E68.Fiber
