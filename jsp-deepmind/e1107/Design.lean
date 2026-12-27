import TemplateCore
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace Erdos1107.Template
open Nat Finset

theorem prime_design (r L : ℕ) (hr : 3≤r) :
    ∃ bs : Fin (r^2) → ℕ, (∀ i, L < bs i ∧ (bs i).Prime) ∧
    ∀ n : ℕ, ∃ i, Blueprint r (bs i) n := by
  have h0 : 0<r := by omega
  have h3 : 0<r^3 := Nat.pow_pos h0
  have h2 : 0<r^2 := Nat.pow_pos h0
  have hd : r ∣ r^3 := dvd_pow_self r (by decide)
  have hp (i : Fin (r^2)) :
      ∃ b, L<b ∧ b.Prime ∧ b+1 ≡ r*(i.val+1) [MOD r^3] := by
    let a := r*(i.val+1)-1
    have ha : 1<a := by
      have : r ≤ r*(i.val+1) := Nat.le_mul_of_pos_right r (Nat.succ_pos i.val)
      dsimp [a]; omega
    have e : a+1=r*(i.val+1) := by dsimp [a] at *; omega
    have hg := (avoid_r hr (by omega : 0<a) (by rw [e];exact Nat.dvd_mul_right _ _)).1
    obtain ⟨b,hb,pb,e'⟩ := Nat.forall_exists_prime_gt_and_modEq L h3.ne' (hg.pow_right 3)
    exact ⟨b,hb,pb,by simpa only [e] using e'.add_right 1⟩
  choose bs hb using hp
  refine ⟨bs,fun i => ⟨(hb i).1,(hb i).2.1⟩,?_⟩
  intro n
  obtain ⟨a,ha,ha',he⟩ := small_rep h2 (n/r)
  let i : Fin (r^2) := ⟨a-1,by omega⟩
  have ei : i.val+1=a := Nat.sub_add_cancel ha
  obtain ⟨_,pb,eb⟩ := hb i
  rw [ei] at eb
  have hd' : r ∣ bs i + 1 := by
    refine modEq_zero_iff_dvd.mp ((eb.of_dvd hd).trans ?_)
    exact modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)
  obtain ⟨hu,hn⟩ := avoid_r hr pb.pos hd'
  obtain ⟨z,hz⟩ := solve_linear (hu.pow_right 3) 1
  have hz' : (bs i)^(r+1)*z^r ≡ bs i [MOD r^3] := by
    rw [_root_.pow_succ' (bs i) r,mul_assoc,←mul_pow]
    simpa only [one_pow,mul_one] using (hz.pow r).mul_left (bs i)
  have hh : bs i+1 ≡ r*(n/r) [MOD r^3] := by
    apply eb.trans
    rw [show r^3=r*r^2 by ring]
    exact he.mul_left' r
  have hmod := Nat.mod_lt n h0
  obtain ⟨x,hx⟩ := select_ones h0 (r-1) (n%r) (by omega)
  refine ⟨i,pb,hn,x,z,?_⟩
  unfold body
  rw [hx,show 1+(n%r + (bs i)^(r+1)*z^r) = n%r+((bs i)^(r+1)*z^r+1) by omega]
  simpa only [Nat.mod_add_div] using ((hz'.add_right 1).trans hh).add_left (n%r)

#print axioms prime_design

theorem hits_all {r b n : ℕ} (hr : 3≤r) (hb : Blueprint r b n) (q : ℕ) (hq : 0<q) :
    Hits r b n q := by
  refine hits_from_cubic hr ?_ hb.2.2 q hq
  intro p pp pd
  rw [(prime_dvd_prime_iff_eq pp hb.1).mp pd]
  exact hb.2.1

/-- r² 个任意大的固定素数已足。选 i 在量化任意 q、L 之前完成。 -/
theorem local_dictionary {r : ℕ} (hr : 3≤r) (B : ℕ) :
    ∃ bs : Fin (r^2) → ℕ, (∀ i, B < bs i ∧ (bs i).Prime) ∧
    ∀ n : ℕ, ∃ i, ∀ (q L : ℕ), 0<q →
      ∃ (y z : ℕ) (x : Fin (r-1) → ℕ),
        L<y ∧ L<z ∧ (∀ j, L<x j) ∧
        y^r + body r (bs i) x z ≡ n [MOD q] ∧
        SumOfRPowerful r (y^r + body r (bs i) x z) := by
  obtain ⟨bs,hb,h⟩ := prime_design r B hr
  refine ⟨bs,hb,fun n => ?_⟩
  obtain ⟨i,hi⟩ := h n
  exact ⟨i,enlarge hr (hits_all hr hi)⟩

#print axioms hits_all
#print axioms local_dictionary
end Erdos1107.Template
