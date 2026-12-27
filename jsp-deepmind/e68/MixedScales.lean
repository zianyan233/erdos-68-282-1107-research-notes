import Mixed

/-! 两尺度的显式整数参数，给出无需渐近分析的绝对幂次结论。 -/
namespace E68.Mixed
open Nat
set_option maxHeartbeats 1000000

private theorem factLow {t v : ℕ} (ht : 3000 ≤ t) (hv : v ≤ 55) :
    t ^ (v*t^(v+2)) ≤ d (t^(v+2)+1) := by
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
  have h3 : n.factorial ≤ d (n+1) := by
    have hp : 1 ≤ n := ha.trans_le hn
    have hl : n.factorial < (n+1).factorial := (Nat.factorial_lt hp).mpr (by omega)
    unfold d
    omega
  refine (Nat.pow_le_pow_right ht0 h1).trans ?_
  rw [pow_mul]
  exact h2.trans h3

private theorem baseUp {t v : ℕ} (ht : 3000 ≤ t) (hv : 38 ≤ v) :
    t^(v+2) + t^19 ≤ t^(v+3) := by
  have ht0 : 0 < t := by omega
  calc
    _ ≤ t^(v+2)+t^(v+2) :=
      Nat.add_le_add_left (Nat.pow_le_pow_right ht0 (by omega)) _
    _ = t^(v+2)*2 := by ring
    _ ≤ t^(v+2)*t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ t (v+2)).symm

private theorem factUp {t v : ℕ} (ht : 3000 ≤ t) (hv : 38 ≤ v) (hv' : v ≤ 55) :
    (t^(v+2)+t^19).factorial ≤ t ^ ((v+4)*t^(v+2)) := by
  have ht0 : 0 < t := by omega
  refine (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (baseUp ht hv) _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right ht0
  have h : (v+3)*t^19 ≤ t^(v+2) := by
    have h1 := Nat.mul_le_mul_right (t^19) (by omega : v+3 ≤ t)
    rw [← pow_succ'] at h1
    exact h1.trans (Nat.pow_le_pow_right ht0 (by omega))
  rw [Nat.mul_add]
  nlinarith

private theorem expBound (t : ℕ) : E (t^19) ≤ t^57 := by
  have he := cubic (t^19)
  rw [← pow_mul] at he
  change 3*E (t^19)+t^19 = t^57 at he
  omega

private theorem costly {M t v : ℕ} (ht : 3000 ≤ t) (hv : 38 ≤ v) (hv' : v ≤ 55)
    (hm : M ≤ t^(2600*t^58)) :
    M*(t^(v+2)+t^19)^E (t^19) < d (t^(v+2)+1) ^ (t^19) := by
  have ht0 : 0 < t := by omega
  have hu : (t^(v+2)+t^19)^E (t^19) ≤ (t^(v+3))^(t^57) :=
    (Nat.pow_le_pow_left (baseUp ht hv) _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos ht0) (expBound _))
  apply lt_of_le_of_lt (Nat.mul_le_mul hm hu)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (factLow ht hv') _)
  rw [← pow_mul, ← pow_add, ← pow_mul, mul_assoc v, ← pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  have h1 : (v+3)*t^57 ≤ 58*t^58 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right ht0 (by decide))
  have h2 : 3000*t^58 ≤ t^(v+2+19) := by
    have h3 := Nat.mul_le_mul_right (t^58) ht
    rw [← pow_succ'] at h3
    exact h3.trans (Nat.pow_le_pow_right ht0 (by omega))
  have h3 : 3000*t^58 ≤ v*t^(v+2+19) :=
    h2.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h4 : 0 < t^58 := Nat.pow_pos ht0
  omega

private theorem makeTest {M t v c e : ℕ} (ht : 3000 ≤ t) (hv : 38 ≤ v) (hv' : v ≤ 55)
    (hm : M ≤ t^(2600*t^58)) (hc : (v+4)*c ≤ 2400) (he : v+2+e = 58) :
    Test M (t^(2400*t^58)) (t^(v+2)) (t^19) (c*t^e) := by
  have ht0 : 0 < t := by omega
  refine ⟨Nat.one_le_pow _ _ ht0, costly ht hv hv' hm, ?_⟩
  apply (Nat.pow_le_pow_left (factUp ht hv hv') _).trans
  rw [← pow_mul, mul_mul_mul_comm (v+4) _ c, ← pow_add, he]
  exact Nat.pow_le_pow_right ht0 (Nat.mul_le_mul_right _ hc)

private theorem overlapRoom {t : ℕ} (ht : 3000 ≤ t) :
    (40*t^1)*(t^57+t^19) ≤ (41*t^16) * safe (t^40+t^19) (t^42) := by
  have ht0 : 0 < t := by omega
  have hl : log 2 (t^42)+1 ≤ t*42 := by
    apply (Nat.log_lt_iff_lt_pow (by decide) (by positivity : t^42 ≠ 0)).mpr
    rw [pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  have h1 : (t^40+t^19)*(log 2 (t^42)+1) ≤ t^41*50 := by
    have hh : (t^40+t^19)*42 ≤ t^40*50 := by
      have ha : 42*t^19 ≤ t^40 := by
        have hb := Nat.mul_le_mul_right (t^19) (by omega : 42 ≤ t)
        rw [← pow_succ'] at hb
        exact hb.trans (Nat.pow_le_pow_right ht0 (by decide))
      rw [add_mul]; omega
    apply (Nat.mul_le_mul_left _ hl).trans
    rw [mul_comm t 42, ← mul_assoc, pow_succ t 40]
    exact (Nat.mul_le_mul_right _ hh).trans (by rw [mul_right_comm])
  have h2 : 3000*t^41 ≤ t^42 := by
    rw [pow_succ t 41, mul_comm (t^41)]
    exact Nat.mul_le_mul_right _ ht
  have h3 : 100*t^41 + 40*t^42 ≤ 41*safe (t^40+t^19) (t^42) := by
    unfold safe
    omega
  have h4 : 40*t^19 ≤ 100*t^56 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht0 (by decide))
  rw [pow_one]
  have hh := Nat.mul_le_mul_left (t^16) h3
  ring_nf at hh ⊢
  have hm := Nat.mul_le_mul_left t h4
  ring_nf at hm
  omega

theorem scaleMiss {M t : ℕ} (hM : 0 < M) (ht : 3000 ≤ t) (hm : M ≤ t^(2600*t^58)) :
    ¬ Cover M (t^(2400*t^58)) := by
  have ht0 : 0 < t := by omega
  have h1 := makeTest (v:=38) (c:=57) (e:=18) ht (by decide) (by decide) hm (by decide) (by decide)
  have h2 := makeTest (v:=55) (c:=40) (e:=1) ht (by decide) (by decide) hm (by decide) (by decide)
  have ho : t^40+t^19 ≤ t^57 :=
    (baseUp ht (le_refl 38)).trans (Nat.pow_le_pow_right ht0 (by decide))
  refine twoScale hM h1 h2 ho (overlapRoom ht) ?_
  have hh : (t^42).factorial ^ (41*t^16) ≤ t^(1722*t^58) := by
    apply (Nat.pow_le_pow_left (Nat.factorial_le_pow _) _).trans
    rw [← pow_mul, ← pow_mul]
    exact le_of_eq (by congr 1; ring)
  have hlo (v : ℕ) (hv : v ≤ 55) : t^(v*t^(v+2)) ≤ (t^(v+2)+1).factorial :=
    (factLow ht hv).trans (Nat.sub_le _ 1)
  apply lt_of_le_of_lt (Nat.mul_le_mul hm hh)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul (Nat.pow_le_pow_left (hlo 38 (by decide)) _)
    (Nat.pow_le_pow_left (hlo 55 (by decide)) _))
  rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (by omega)
  ring_nf
  have hh' : 0 < t^58 := Nat.pow_pos ht0
  omega

#print axioms scaleMiss
end E68.Mixed
