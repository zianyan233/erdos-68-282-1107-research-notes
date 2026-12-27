import FreeFifth
/-! AI：显式门槛与固定指数窗，N 无限增长时不要求固定乘子或指定同余类。 -/
namespace Erdos1107.Flex
open Nat Finset Filter

theorem omega_bound {a m : ℕ} (ha : 1≤a) (hm : 0<m) :
    a^m.primeFactors.card ≤ a^a*m := by
  let S := m.primeFactors
  let T := S.filter fun p => p<a
  have hT : T.card≤a := by
    rw [← card_range a] -- 仅右端
    apply card_le_card
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  have h : (∏ _ ∈ S,a) ≤ ∏ p ∈ S, (if p<a then a else 1)*p := by
    apply Finset.prod_le_prod
    intro i hi
    by_cases hl : i<a
    · simpa only [hl, ↓reduceIte] using (Nat.le_mul_of_pos_right a (mem_primeFactors.mp hi).1.pos)
    · simpa [hl] using le_of_not_gt hl
  rw [prod_const, prod_mul_distrib,← prod_filter,prod_const] at h
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right ha hT)
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))

def cst (a : ℕ) := 90^(40*a)*(6^(40*a))^(6^(40*a))

theorem subpower (a : ℕ) {m : ℕ} (hm : 0<m) : budget m ^ a ≤ cst a*m := by
  let u := 6^m.primeFactors.card
  have hu : 0<u := Nat.pow_pos (by decide)
  have h : 10*(8*u+1)≤90*u := by omega
  unfold budget height
  rw [← pow_mul]
  calc
    _ ≤ (90*u)^(40*a) := Nat.pow_le_pow_left h _
    _ = 90^(40*a)*(6^(40*a))^m.primeFactors.card := by
      unfold u
      rw [mul_pow,←pow_mul,mul_comm m.primeFactors.card,pow_mul 6 (40*a)]
    _ ≤ 90^(40*a)*((6^(40*a))^(6^(40*a))*m) :=
      Nat.mul_le_mul_left _ (omega_bound (Nat.pow_pos (by decide)) hm)
    _ = _ := by unfold cst; ring

def threshold (q : ℕ) := cst (24*q*2)

theorem small_cost {n m : ℕ} (hm : 0<m) (hmn : m≤n)
    {q : ℕ} (hn : threshold q ≤ n) : budget m ^ (24*q)≤n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [← pow_mul,pow_two n]
  exact (subpower _ hm).trans (Nat.mul_le_mul hn hmn)

private lemma convert_exp (H T m q : ℕ) :
    (H^15*(T^24*m^3))^q=(H^5*m)^(3*q)*T^(24*q) := by
  rw [show H^15*(T^24*m^3)=(H^5*m)^3*T^24 by ring,
     mul_pow, pow_mul (H^5*m) 3, pow_mul T 24]

set_option maxHeartbeats 800000 in
/-- n^(3/20+1/(20q)) ≤ H ≤ n^(1/6−1/(6q))，用纯整数形式避免舍入。 -/
theorem fifth_window {n q H : ℕ} (hq : 0<q) (hn : 0<n) (ht : threshold q≤n)
    (hd : H^5 ∣ n) (hl : n^(3*q+1)≤H^(20*q)) (hu : H^(6*q)*n≤n^q) :
    PositiveFour n := by
  obtain ⟨m,rfl⟩ := hd
  have hp := Nat.pos_of_mul_pos_right hn
  have hH : 0<H := by
    by_contra! h
    have : H=0 := by omega
    simp [this] at hp
  have hm := Nat.pos_of_mul_pos_left hn
  have hmn := Nat.le_mul_of_pos_left m hp
  let N := H^5*m
  let T := budget m
  have hT : T^(24*q)≤N := small_cost hm hmn ht
  have h0 : 0<T := by unfold T budget height; positivity
  have hq0 := Nat.ne_of_gt hq
  have hT' : T^q≤N := (Nat.pow_le_pow_right h0 (by omega : q≤24*q)).trans hT
  apply arbitrary_fifth hH hm
  · apply Nat.le_of_mul_le_mul_left _ hp
    apply (Nat.pow_le_pow_iff_left hq0).mp
    calc
      _ = H^(6*q)*T^q := by
        change (H^5*(H*T))^q=_
        rw [← mul_assoc, ← _root_.pow_succ, mul_pow, pow_mul H]
      _ ≤ _ := (Nat.mul_le_mul_left _ hT').trans hu
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=15) hH)
    apply (Nat.pow_le_pow_iff_left hq0).mp
    calc
      _ = (H^5*m)^(3*q)*T^(24*q) := convert_exp H T m q
      _ ≤ N^(3*q)*N := Nat.mul_le_mul_left _ hT
      _ = N^(3*q+1) := (_root_.pow_succ _ _).symm
      _ ≤ H^(20*q) := hl
      _ = _ := by rw [← pow_add H 15 5, ← pow_mul]

theorem fifth_eventually (q : ℕ) (hq : 0<q) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, H^5 ∣ n → n^(3*q+1)≤H^(20*q) →
      H^(6*q)*n≤n^q → SumOfRPowerful 3 n := by
  filter_upwards [eventually_ge_atTop (threshold q),eventually_ge_atTop 1] with n ht hn
  exact fun _ hd hl hu => positive_goal (fifth_window hq hn ht hd hl hu)

#print axioms omega_bound
#print axioms subpower
#print axioms fifth_window
#print axioms fifth_eventually
end Erdos1107.Flex
