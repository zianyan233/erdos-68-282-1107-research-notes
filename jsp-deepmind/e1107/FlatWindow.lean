import FlatClear
import FifthWindow

/-! 五次窗的 H 大端。只有 6H 模 8 的一类可能需要 q>1。 -/
namespace Erdos1107.Flex.Flat
open Nat Finset Filter
set_option exponentiation.threshold 1000
set_option maxRecDepth 4096

lemma costs {L F S d q m : ℕ} (ht : Table L F S) (hp : 0<d) (hd : d≤2*q) :
    let W := weight S d m
    0<W ∧ 2*W*(L+1) ≤ 10^123*q^3 ∧
      27*(W*S)^7 ≤ W^3*(10^581*q^12) := by
  obtain ⟨_,hs,hs',hl,_⟩ := ht
  let W := weight S d m
  have hw : 0<W := Nat.mul_pos (Nat.pow_pos (out_pos hs _)) (Nat.pow_pos hp)
  have hb : W ≤ (10^25)^4*(2*q)^3 := Nat.mul_le_mul
    (Nat.pow_le_pow_left ((Nat.le_of_dvd hs (out_dvd _ _)).trans hs') _)
    (Nat.pow_le_pow_left hd _)
  refine ⟨hw,?_,?_⟩
  · calc
      _ ≤ 2*((10^25)^4*(2*q)^3)*(10^21+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (Nat.succ_le_succ hl)
      _ = (2*(10^25)^4*2^3*(10^21+1))*q^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · calc
      _ = W^3*(27*W^4*S^7) := by ring
      _ ≤ W^3*(27*((10^25)^4*(2*q)^3)^4*(10^25)^7) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left hb _)) (Nat.pow_le_pow_left hs' _))
      _ = W^3*((27*((10^25)^4*2^3)^4*(10^25)^7)*q^12) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem flat_window {H m q : ℕ} (hH : 0<H) (hq : 0<q) (hc : Clause q m H)
    (hl : 10^123*q^3*H ≤ m) (hu : 10^581*q^12*m^2 ≤ H^3) :
    PositiveFour (H^5*m) := by
  obtain ⟨L,F,S,d,ht,hp,hd,hsafe,ha⟩ := select hq hc
  let W := weight S d m
  obtain ⟨hw,hb,hj⟩ := costs (m:=m) ht hp hd
  obtain ⟨ht,hs,_,_,h8,hf,hg⟩ := ht
  have h1 : 2*W*(L+1)*H ≤ m := (Nat.mul_le_mul_right _ hb).trans hl
  rw [mul_add,mul_one,add_mul] at h1
  have h2 : 27*(W*S)^7*m^2 ≤ (W*H)^3 := calc
    _ ≤ W^3*(10^581*q^12)*m^2 := Nat.mul_le_mul_right _ hj
    _ = W^3*(10^581*q^12*m^2) := by ring
    _ ≤ _ := by rw [mul_pow W];exact Nat.mul_le_mul_left _ hu
  have h3 : W*H≤m := by nlinarith
  have hm : 0<m := (Nat.mul_pos hw hH).trans_le h3
  have h4 : 27*(W*S)^7 ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) hm)
    apply h2.trans
    rw [show m*m^2=m^3 by ring]
    exact Nat.pow_le_pow_left h3 _
  apply fill hH hw (weight_full _ _ _) ht (Nat.mul_pos hw hs) (dvd_refl _)
    (fixed_clear hs h8 hf hg hsafe ha) _ h2
  nlinarith

theorem regular {H m : ℕ} (hH : 0<H) (h : ¬2 ∣ H → ¬m ≡ 6*H [MOD 8])
    (hl : 10^123*H ≤ m) (hu : 10^581*m^2 ≤ H^3) :
    SumOfRPowerful 3 (H^5*m) := by
  exact positive_goal (flat_window hH (by decide : 0<1)
    (fun hn he => False.elim (h hn he)) (by simpa) (by simpa))

lemma small_sign {m : ℕ} (hm : 0<m) :
    ∃ q, 0<q ∧ q≤25*6^m.primeFactors.card ∧ q%4=3 ∧
      ∀ p, p.Prime → p ∣ q → ¬p ∣ m := by
  let s := m.primeFactors.filter fun p => 5≤p
  have hs : ∀ p ∈ s, p.Prime ∧ 5≤p := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    exact ⟨(mem_primeFactors.mp hx).1,hy⟩
  obtain ⟨j,hj,h8,h⟩ := Small.sieve s 2 hs
  have h' := hj.trans (Nat.mul_le_mul_left 8
    (Nat.pow_le_pow_right (by decide) (card_le_card (filter_subset _ _))))
  have h6 : 0<6^m.primeFactors.card := by positivity
  unfold Nat.ModEq at h8
  refine ⟨3*j+1,by omega,by omega,by omega,?_⟩
  intro p hp hd he
  by_cases h5 : 5≤p
  · exact (h p (mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hp,he,hm.ne'⟩,h5⟩)).1 hd
  have h4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have := hp.two_le
  rcases (show p=2∨p=3 by omega) with rfl|rfl <;> omega

#print axioms costs
#print axioms flat_window
#print axioms regular
#print axioms small_sign
end Erdos1107.Flex.Flat
