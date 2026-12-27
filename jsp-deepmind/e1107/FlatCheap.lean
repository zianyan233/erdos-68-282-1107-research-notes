import FlatShape
import FlatTail
import Finite
/-! 旧的 45 个真漏点中五个 m 的 mH⁶ 逐点提升。 -/
namespace Erdos1107.Flex.Flat
open Nat Filter

lemma solvable (H u : ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ k : ℕ, ¬p ∣ H → k*H ≡ u [MOD p] := by
  by_cases h : p ∣ H
  · exact ⟨0,fun hn => False.elim (hn h)⟩
  obtain ⟨k,hk⟩ := Template.solve_linear (hp.coprime_iff_not_dvd.mpr h).symm u
  exact ⟨k,fun _ => by rwa [mul_comm]⟩

def Compatible (m H p d : ℕ) : Prop :=
  ¬p ∣ H → m ≡ 1700*H [MOD p] → m ≡ 1700*H [MOD d]

lemma cheap_clear {H m : ℕ} (h2 : Compatible m H 2 8)
    (h3 : Compatible m H 3 9) (h5 : Compatible m H 5 25) :
    ∃ k : ℕ, Clear H m ((1700+3600*k)*H) 54000 := by
  obtain ⟨u,hu⟩ := solvable H ((m+H)/9) (show Nat.Prime 3 by decide)
  obtain ⟨v,hv⟩ := solvable H (3*H+4*(m/25)) (show Nat.Prime 5 by decide)
  obtain ⟨k,hk3,hk5⟩ := chineseRemainder (by decide : Nat.Coprime 3 5) u v
  refine ⟨k,?_⟩
  intro p hp hd he
  by_cases hh : p ∣ H
  · exact .inl hh
  right
  have hpd : p=2 ∨ p=3 ∨ p=5 := by
    rw [show 54000=2^4*3^3*5^3 by decide] at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with (h|h)|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
  rw [add_mul,mul_assoc] at he ⊢
  rcases hpd with rfl|rfl|rfl
  · refine ⟨by decide,?_⟩
    specialize h2 hh
    unfold Nat.ModEq at *
    omega
  · refine ⟨by decide,?_⟩
    have hx := (hk3.mul_right H).trans (hu hh)
    specialize h3 hh
    unfold Nat.ModEq at *
    omega
  · refine ⟨by decide,?_⟩
    have hx := (hk5.mul_right H).trans (hv hh)
    specialize h5 hh
    unfold Nat.ModEq at *
    omega

theorem cheap_range {H m : ℕ} (hH : 0<H)
    (hl : 313*H+54000^7≤m) (hu : 27*54000^7*m^2≤H^3)
    (h2 : Compatible m H 2 8) (h3 : Compatible m H 3 9)
    (h5 : Compatible m H 5 25) : PositiveFour (H^5*m) := by
  obtain ⟨k,hk⟩ := cheap_clear h2 h3 h5
  have ht : Strip 313 (1700+3600*k) 3600 := by
    intro h t hh hx hy he
    apply cheap h t hh hx hy
    apply he.trans
    exact ModEq.mul_right _ (by unfold Nat.ModEq;omega)
  apply fill hH (by decide : 0<1) (full_pow 1 3) ht (by decide : 0<54000)
    (by decide)
  · simpa using hk
  · simpa using hl
  · simpa using hu

lemma scale_compatible {p d m H : ℕ} (hp : p.Prime)
    (h : m ≡ 1700 [MOD p] → m ≡ 1700 [MOD d]) : Compatible (m*H) H p d := by
  intro hn he
  exact (h (ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hn) he)).mul_right H

theorem sixth_cheap {H m : ℕ} (hm : 314≤m)
    (h2 : m ≡ 1700 [MOD 2] → m ≡ 1700 [MOD 8])
    (h3 : m ≡ 1700 [MOD 3] → m ≡ 1700 [MOD 9])
    (h5 : m ≡ 1700 [MOD 5] → m ≡ 1700 [MOD 25])
    (hH : 27*54000^7*m^2≤H) : PositiveFour (m*H^6) := by
  have e : 54000^7≤H := by
    have h := Nat.le_self_pow (by decide : 2≠0) m
    omega
  have hl := Nat.mul_le_mul_right H hm
  rw [show m*H^6=H^5*(m*H) by ring]
  apply cheap_range (by omega) (by omega) _ (scale_compatible (by decide) h2)
    (scale_compatible (by decide) h3) (scale_compatible (by decide) h5)
  rw [mul_pow,←mul_assoc,show H^3=H*H^2 by ring]
  exact Nat.mul_le_mul_right _ hH

theorem lifted_gaps (m : ℕ) (hm : m ∈ ([327,444,975,1167,1821] : List ℕ)) :
    ¬SumOfRPowerful 3 m ∧ ∀ᶠ H in atTop, SumOfRPowerful 3 (m*H^6) := by
  constructor
  · apply (not_congr (exact_10000 m (by simp at hm;omega))).mpr
    rw [not_not]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  filter_upwards [eventually_ge_atTop (27*54000^7*m^2)] with H hH
  apply positive_goal
  refine sixth_cheap ?_ ?_ ?_ ?_ hH <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm <;>
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms cheap_clear
#print axioms cheap_range
#print axioms sixth_cheap
#print axioms lifted_gaps
end Erdos1107.Flex.Flat
