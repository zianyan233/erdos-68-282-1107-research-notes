import Local
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring

/-! 两个不同素数生成的单子：整数鸽巢，无需超越数论。 -/
namespace Erdos1107.Window
open Nat

def Smooth (S z : ℕ) : Prop := 0 < z ∧ ∀ p, p.Prime → p ∣ z → p ∣ S

lemma Smooth.of_dvd {S z : ℕ} (hz : 0 < z) (h : z ∣ S) : Smooth S z :=
  ⟨hz,fun _ _ d => d.trans h⟩

lemma Smooth.mul {S u v : ℕ} (hu : Smooth S u) (hv : Smooth S v) : Smooth S (u*v) := by
  refine ⟨Nat.mul_pos hu.1 hv.1,?_⟩
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (hu.2 p hp) (hv.2 p hp)

lemma Smooth.pow {S u : ℕ} (hu : Smooth S u) (a : ℕ) : Smooth S (u^a) := by
  exact ⟨Nat.pow_pos hu.1,fun p hp h => hu.2 p hp (hp.dvd_of_dvd_pow h)⟩

lemma Smooth.full {S z : ℕ} (h : Smooth S z) (r : ℕ) : Full r (S^r*z) := by
  intro p hp
  obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hp
  have d : p ∣ S := (pp.dvd_mul.mp pd).elim pp.dvd_of_dvd_pow (h.2 p pp)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d r) z

private lemma inj_sup {p q i j a b : ℕ} (hq : q.Prime) (h : ¬ q ∣ p) (hij : i < j) :
    q^i*p^a ≠ q^j*p^b := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hij)
  intro eq
  rw [hk,pow_add,_root_.pow_succ, mul_assoc,mul_assoc] at eq
  have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq.pos) eq
  exact h (hq.dvd_of_dvd_pow (he ▸ (dvd_mul_right q (q^k*p^b)) : q ∣ p^a))

private lemma close_bin {M H a b : ℕ} (hM : 0 < M) (ha : M ≤ a) (_hab : a < b)
    (he : H*a/M=H*b/M) : H*b < (H+1)*a := by
  have hb := Nat.lt_mul_div_succ (H*b) hM
  rw [← he, Nat.mul_add, Nat.mul_one] at hb
  have hc := Nat.mul_div_le (H*a) M
  rw [Nat.add_mul,one_mul]
  omega

theorem close_ratio {p q S : ℕ} (hp : 1 < p) (hq : q.Prime) (hne : ¬ q ∣ p)
    (hps : p ∣ S) (hqs : q ∣ S) {H : ℕ} (hH : 0 < H) :
    ∃ P Q, Smooth S P ∧ Smooth S Q ∧ Q<P ∧ H*P < (H+1)*Q := by
  let t := H*p
  let m := log p (q^t)
  let M := p^m
  let f := fun i : Fin (t+1) => q^i.val*p^(m-log p (q^i.val))
  have hp0 : 0 < p := by omega
  have hm : 0<M := Nat.pow_pos hp0
  have hf (i : Fin (t+1)) : M ≤ f i ∧ f i < p*M := by
    have hl : log p (q^i.val) ≤ m :=
      log_mono_right (Nat.pow_le_pow_right hq.pos (Nat.le_of_lt_succ i.isLt))
    have e : M = p^log p (q^i.val)*p^(m-log p (q^i.val)) := by
      rw [← pow_add, Nat.add_sub_of_le hl]
    rw [e]
    refine ⟨Nat.mul_le_mul_right _ (pow_log_le_self p (pow_ne_zero _ hq.ne_zero)),?_⟩
    rw [← mul_assoc,← _root_.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (lt_pow_succ_log_self hp _) (Nat.pow_pos hp0)
  have hs (i : Fin (t+1)) : Smooth S (f i) :=
    ((Smooth.of_dvd hq.pos hqs).pow _).mul ((Smooth.of_dvd hp0 hps).pow _)
  let g : Fin (t+1) → Fin t := fun i => ⟨H*f i/M, by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [show t=H*p by rfl,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (hf i).2 hH⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have he' : H*f i/M=H*f j/M := congrArg Fin.val he
  have hfne : f i ≠ f j := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h|h
    · exact inj_sup hq hne h
    · exact (inj_sup hq hne h).symm
  rcases lt_or_gt_of_ne hfne with h|h
  · exact ⟨_,_,hs j,hs i,h,close_bin hm (hf i).1 h he'⟩
  · exact ⟨_,_,hs i,hs j,h,close_bin hm (hf j).1 h he'.symm⟩

#print axioms close_ratio
end Erdos1107.Window
