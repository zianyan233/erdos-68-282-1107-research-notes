import Local
namespace Erdos1107
open Nat

/-- 给单位类加 q 的倍数以避开 d 的所有素因子。 -/
lemma shift_unit {q b d : ℕ} (hd : 0 < d) (hb : b.Coprime q) :
    ∃ B, B.Coprime (q*d) ∧ B ≡ b [MOD q] := by
  let f := fun p => if p ∣ b then 1 else 0
  obtain ⟨t,_,_,h⟩ := avoid hd f
  have e : b+q*t ≡ b [MOD q] := by
    simp
  refine ⟨b+q*t,?_,e⟩
  apply Coprime.symm
  refine coprime_of_dvd fun p pp hp he => ?_
  have hf : ¬p ∣ q ∨ ¬p ∣ b := by
    by_cases hq : p ∣ q
    · exact Or.inr (fun hpb => Nat.not_coprime_of_dvd_of_dvd pp.one_lt hpb hq hb)
    · exact Or.inl hq
  rcases pp.dvd_mul.mp hp with pq|pd
  · exact (hf.resolve_left (not_not.mpr pq)) ((e.dvd_iff pq).mp he)
  · have ha := ((h p pp pd).mul_left q).add_left b
    have hf' := (ha.dvd_iff (dvd_refl p)).mp he
    by_cases hpb : p ∣ b
    · have hsum : p ∣ b + q := by simpa [f,hpb] using hf'
      exact (hf.resolve_right (not_not.mpr hpb)) ((Nat.dvd_add_right hpb).mp hsum)
    · simp [f,hpb] at hf'

theorem two_full_coprime {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (n : ℕ) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ Full r x ∧ Full r y ∧ x+y ≡ n [MOD q] := by
  obtain ⟨c,a,b,hc,_,hcf,ha,hb,e⟩ := local_units hq hr n
  obtain ⟨u,hu,_,huf,ea⟩ := unit_full hq ha r
  have hx := Nat.mul_pos hc hu
  obtain ⟨B,hB,eB⟩ := shift_unit hx hb
  obtain ⟨v,hv,_,hvf,ev⟩ := unit_full (Nat.mul_pos hq hx) hB r
  have hvb : v.Coprime (q*(c*u)) := ev.gcd_eq.trans hB
  exact ⟨c*u,v,hx,hv, Nat.Coprime.of_dvd_left (Nat.dvd_mul_left _ q) hvb.symm,
    full_mul hcf huf,hvf, ((ea.mul_left c).add
      ((ev.of_dvd (Nat.dvd_mul_right q _)).trans eB)).trans e⟩

lemma grow_full {r q x : ℕ} (hr : 0 < r) (hq : 0 < q) (hx : 0 < x)
    (hf : Full r x) (L : ℕ) :
    ∃ y, L < y ∧ Full r y ∧ y ≡ x [MOD q] := by
  let t := L*q + 1
  have ht : L < t := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hq)
  have he : t ≡ 1 [MOD q] := by
    simpa only [zero_add] using (modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left q L)).add_right 1
  refine ⟨x*t^r,?_,full_mul hf (full_pow t r),?_⟩
  · exact ht.trans_le ((Nat.le_self_pow hr.ne' t).trans (Nat.le_mul_of_pos_left _ hx))
  · simpa only [one_pow,mul_one] using (he.pow r).mul_left x

/-- 每个等差数列有任意大且互素的两项见证，仍然不主张该数列最终全覆盖。 -/
theorem primitive_in_progression {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (n L : ℕ) :
    ∃ x y, L < x ∧ x < y ∧ x.Coprime y ∧ Full r x ∧ Full r y ∧
      x+y ≡ n [MOD q] ∧ SumOfRPowerful r (x+y) := by
  obtain ⟨a,b,ha,hb,hab,hfa,hfb,e⟩ := two_full_coprime hq hr n
  obtain ⟨x,hx,hfx,ex⟩ := grow_full hr (Nat.mul_pos hq hb) ha hfa L
  have hxb : x.Coprime b := (ex.of_dvd (Nat.dvd_mul_left _ q)).gcd_eq.trans hab
  obtain ⟨y,hy,hfy,ey⟩ := grow_full hr (Nat.mul_pos hq (Nat.zero_lt_of_lt hx)) hb hfb x
  have hyx : y.Coprime x := (ey.of_dvd (Nat.dvd_mul_left _ q)).gcd_eq.trans hxb.symm
  refine ⟨x,y,hx,hy,hyx.symm,hfx,hfy, ((ex.of_dvd (Nat.dvd_mul_right q _)).add
    (ey.of_dvd (Nat.dvd_mul_right q _))).trans e, [x,y], ?_,?_,?_⟩
  · simp only [List.length_cons,List.length_nil]; omega
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact hfx
    · exact hfy
  · simp
#print axioms two_full_coprime
#print axioms primitive_in_progression
end Erdos1107
