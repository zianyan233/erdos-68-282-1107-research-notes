import UnitSegment
/-! AZ：只需固定 2,3,5 的限制时，单一原始进程可以绕任意给定模数。 -/
namespace Erdos1107.UnitPencil
open Nat

theorem congrL {m n p : ℕ} (he : m ≡ n [MOD p]) :
    L (255459*m) ≡ L (255459*n) [MOD p] := by
  have hx : X (255459*m) ≡ X (255459*n) [MOD p] :=
    ((he.mul_left 255459).mul_left 200).add_right 21
  apply (hx.mul_left 300).mul
  apply ModEq.add_left_cancel ((hx.pow 2).add_right 16)
  unfold U
  rw [Nat.add_sub_of_le (Upos _).le, Nat.add_sub_of_le (Upos _).le]
  exact (hx.pow 4).mul_left 3

/-- L(0),L(255459) 的 gcd 只有 2,3,5 支撑，逐素数选择其中一个模板。 -/
theorem steer {q : ℕ} (hq : 0<q) (hu : q.Coprime 30) (j : ℕ) :
    ∃ m, j*q<m ∧ m≤(j+1)*q ∧ (L (255459*m)).Coprime q := by
  let f (p : ℕ) := if p ∣ L 0 then 1 else 0
  obtain ⟨b,hb,hbq,he⟩ := avoid hq f
  refine ⟨b+j*q,by omega,by rw [Nat.add_mul,one_mul]; omega,?_⟩
  refine coprime_of_dvd fun p pp hl hp => ?_
  have hq0 : b+j*q ≡ b [MOD p] := by
    have h := modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hp j)
    simpa using h.add_left b
  have hd := modEq_zero_iff_dvd.mp ((congrL (hq0.trans (he p pp hp))).symm.trans
    (modEq_zero_iff_dvd.mpr hl))
  by_cases hh : p ∣ L 0
  · simp only [f,ite_eq_left hh,mul_one] at hd
    have h30 := pp.dvd_of_dvd_pow (show p ∣ 30^3 from dvd_trans (Nat.dvd_gcd hh hd) (by decide))
    exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hp h30 hu
  · simp only [f,ite_eq_right hh,mul_zero] at hd
    exact hh hd

lemma hit {q d : ℕ} (hq : 0<q) (hu : d.Coprime q) (x n : ℕ) :
    ∃ i<q, x+d*i ≡ n [MOD q] := by
  obtain ⟨k,hk,hk'⟩ := chineseRemainder hu 0 1
  obtain ⟨t,rfl⟩ := modEq_zero_iff_dvd.mp hk
  obtain ⟨b,hb⟩ := mod_compl hq x n
  refine ⟨t*b%q,Nat.mod_lt _ hq,?_⟩
  apply ModEq.trans _ hb
  apply ModEq.add_left
  apply ((mod_modEq (t*b) q).mul_left d).trans
  simpa only [mul_assoc,one_mul] using hk'.mul_right b

/-- 每次选一条长串；任何一个长度 q 的子段均覆盖全部剩余类。 -/
theorem cycle {q : ℕ} (hq : 0<q) (hu : q.Coprime 30) (J : ℕ) :
    ∃ m, (J+1)*q<m ∧ m≤(J+2)*q ∧
      let v := 255459*m
      let n := H v+L v*(4*v)
      0<L v ∧ Coprime n (L v) ∧ (L v).Coprime q ∧
      (∀ i≤v, Flex.PositiveFour (n+L v*i)) ∧
      ∀ a r, a+q≤v+1 → ∃ i<q, n+L v*(a+i) ≡ r [MOD q] ∧
        SumOfRPowerful 3 (n+L v*(a+i)) := by
  obtain ⟨m,hm,bm,hl⟩ := steer hq hu (J+1)
  refine ⟨m,hm,bm,?_⟩
  intro v n
  have hv : 1≤v := by dsimp [v]; omega
  have hpos (i : ℕ) (hi : i≤v) : Flex.PositiveFour (n+L v*i) := by
    dsimp [n]
    rw [add_assoc,←Nat.mul_add]
    exact valid hv hi
  refine ⟨Lpos v,(coprime_add_mul_left_left _ _ _).mpr (unit m),hl,hpos,?_⟩
  intro a r ha
  obtain ⟨i,hi,he⟩ := hit hq hl (n+L v*a) r
  refine ⟨i,hi,?_,Flex.positive_goal (hpos _ (by omega))⟩
  rw [Nat.mul_add,←add_assoc]
  exact he

#print axioms congrL
#print axioms steer
#print axioms hit
#print axioms cycle
end Erdos1107.UnitPencil
