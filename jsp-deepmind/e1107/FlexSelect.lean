import FlexWeight
namespace Erdos1107.Flex
open Nat Finset

def Align (j H m : ℕ) : Prop :=
  2 ∣ F j ∧ (¬ 2 ∣ H → 2 ∣ m → m ≡ F j*H [MOD 8])

lemma choose8 (H m : ℕ) :
    ∃ a : ℕ, a%2=1 ∧ Align a H m := by
  have tab : ∀ h n : Fin 8, ∃ a : Fin 8, a.val%2=1 ∧
      2 ∣ F a.val ∧ (¬ 2 ∣ h.val → 2 ∣ n.val → n.val ≡ F a.val*h.val [MOD 8]) := by
    decide
  obtain ⟨a,ha,h2,h⟩ := tab ⟨H%8,by omega⟩ ⟨m%8,by omega⟩
  refine ⟨a,ha,h2,?_⟩
  intro ho he
  dsimp at h
  exact (mod_modEq m 8).symm.trans
    ((h (by omega) (by omega)).trans ((mod_modEq H 8).mul_left (F a)))

theorem small_parameter (H m : ℕ) (hm : 0<m) :
    ∃ j : ℕ, j ≤ 8*6^m.primeFactors.card ∧ j%2=1 ∧ Align j H m ∧ Avoid j m := by
  obtain ⟨a,ha,h2,he⟩ := choose8 H m
  let s := m.primeFactors.filter fun p => 5≤p
  have hs : ∀ p ∈ s, p.Prime ∧ 5≤p := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    exact ⟨(mem_primeFactors.mp hx).1,hy⟩
  obtain ⟨j,hj,ej,h⟩ := Small.sieve s a hs
  have e2 := ej.of_dvd (by decide : 2 ∣ 8)
  have ef := Fcongr ej
  have hf : 2 ∣ F j := (ef.dvd_iff (by decide : 2 ∣ 8)).mpr h2
  refine ⟨j,hj.trans (Nat.mul_le_mul_left 8
    (Nat.pow_le_pow_right (by decide) (card_le_card (filter_subset _ _)))),
    (show j%2=a%2 from e2).trans ha, ⟨hf,?_⟩,?_⟩
  · intro ho hm
    exact (he ho hm).trans (ef.symm.mul_right H)
  · intro p hp ho hd
    by_cases ht : 5≤p
    · exact h p (mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩,ht⟩)
    have h4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    have := hp.two_le
    obtain rfl : p=3 := by omega
    unfold b
    omega

def B (j m : ℕ) := w j m * S j

lemma wpos {j : ℕ} (hj : 0<j) (m : ℕ) : 0<w j m :=
  Nat.pow_pos (out_pos (Spos hj) _)

lemma Bpos {j : ℕ} (hj : 0<j) (m : ℕ) : 0<B j m :=
  Nat.mul_pos (wpos hj m) (Spos hj)

lemma Bd8 {j : ℕ} (hj : j%2=1) (m : ℕ) : 8 ∣ B j m := dvd_mul_of_dvd_right (S8 hj) _

lemma BdP {j m p : ℕ} (hp : p.Prime) : p ∣ B j m ↔ p ∣ S j := by
  constructor
  · intro h
    exact (hp.dvd_mul.mp h).elim (fun hw =>
      dvd_trans (hp.dvd_of_dvd_pow (show p ∣ out (S j) (2*m) ^ 6 from hw)) (out_dvd _ _)) id
  · exact fun h => dvd_mul_of_dvd_right h _

/-- 对于目标余量 U，只可能在 H 所含素数上有低次公共素因子。 -/
theorem shared {j m H D U : ℕ} (hj : j%2=1)
    (ha : Avoid j m) (hal : Align j H m) (hd : ¬2 ∣ D)
    (hB : ∀ p, p.Prime → p ∣ B j m → p ∣ D → ¬p ∣ m)
    (he : m ≡ U+w j m*F j*H*D^6 [MOD B j m])
    (p : ℕ) (hp : p.Prime) (hpB : p ∣ B j m) (hpU : p ∣ U) :
    p ∣ H ∨ (p=2 ∧ p^3 ∣ U) := by
  by_cases ho : p=2
  · subst p
    by_cases hh : 2 ∣ H
    · exact Or.inl hh
    have hc := he.of_dvd (Bd8 hj m)
    have hm : 2 ∣ m := by
      apply (hc.dvd_iff (by decide : 2∣8)).mpr
      exact dvd_add hpU (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hal.1 _) _) _)
    have d6 : D^6 ≡ 1 [MOD 8] := by simpa [←pow_mul] using (sq8 hd).pow 3
    have ht : w j m*F j*H*D^6 ≡ m [MOD 8] := by
      have h := (((w8 j m).mul_right (F j)).mul_right H).mul d6
      simpa only [one_mul,mul_one] using h.trans (by simpa only [one_mul,mul_one] using
        (hal.2 hh hm).symm : 1*F j*H*1 ≡ m [MOD 8])
    refine Or.inr ⟨rfl,?_⟩
    apply modEq_zero_iff_dvd.mp
    apply ModEq.add_right_cancel' (w j m*F j*H*D^6)
    rw [zero_add]
    exact hc.symm.trans ht.symm
  have hs := (BdP hp).mp hpB
  have hc := he.dvd_iff hpB
  have hwm : p ∣ w j m → ¬p ∣ m :=
    fun h => hp.coprime_iff_not_dvd.mp ((wunit j m).of_dvd_left h)
  have hm : p ∣ m := by
    by_contra hm
    have hw := w_contains hp ho (Spos (by omega)) hs hm
    exact hm (hc.mpr (dvd_add hpU (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw _) _) _)))
  have hf := coprime_part hp ho (ha p hp ho hm).1 (ha p hp ho hm).2 hs
  have hh := (Nat.dvd_add_right hpU).mp (hc.mp hm)
  rcases hp.dvd_mul.mp hh with hh|hh
  · rcases hp.dvd_mul.mp hh with hh|hh
    · rcases hp.dvd_mul.mp hh with hh|hh
      · exact False.elim (hwm hh hm)
      · exact False.elim (hf hh)
    · exact Or.inl hh
  · exact False.elim (hB p hp hpB (hp.dvd_of_dvd_pow hh) hm)

#print axioms small_parameter
#print axioms shared
end Erdos1107.Flex
