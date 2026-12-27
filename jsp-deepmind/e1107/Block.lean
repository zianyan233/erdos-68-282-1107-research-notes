import Weight
import Mathlib.Tactic.FieldSimp
namespace Erdos1107.Cost
open Nat Finset
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def top (r : ℕ) := 61^r/10^r
def hits (r : ℕ) : Finset ℕ := by
  classical
  exact (range (top r + 1)).filter (SumOfRPowerful r)

lemma top_le (r : ℕ) : (top r : ℚ) ≤ (61/10:ℚ)^r := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (61^r) (10^r)

lemma top_lt {r : ℕ} (h : 0<r) : top r < 7^r := by
  refine (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10))).mpr ?_
  rw [← mul_pow]
  exact (Nat.pow_lt_pow_iff_left h.ne').mpr (by decide)

private lemma cut {r n p a d t : ℕ}
    (hr : 0<r) (hrt : r≤500*t) (hn : n≤top r) (_hp : 0<p)
    (hl : 10*p≤61) (h : 61^500 < (10*p)^500*p^d)
    (ha : p^r*a ≤ n) : a<p^(d*t) := by
  have ht : 0<t := by omega
  have e := Nat.mul_le_mul_left (10^r) (ha.trans hn)
  rw [← mul_assoc,← mul_pow] at e
  have x := e.trans (Nat.mul_div_le (61^r) (10^r))
  have u := Nat.mul_le_mul_left ((10*p)^(500*t-r)) x
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hrt] at u
  have y : (10*p)^(500*t-r)*61^r ≤ 61^(500*t) := by
    calc
      _ ≤ 61^(500*t-r)*61^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hrt]
  have z := (Nat.pow_lt_pow_iff_left ht.ne').mpr h
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul] at z
  exact Nat.lt_of_mul_lt_mul_left ((u.trans y).trans_lt z)

theorem raw_count {r t : ℕ} (hr : 0<r) (hrt : r≤500*t) :
    (hits r).card ≤ (eligible r (805*t) (323*t) (62*t) (top r/6^r+1)).card := by
  classical
  apply le_trans _ (Finset.card_image_le (f:=read r))
  apply card_le_card
  intro n hn
  obtain ⟨hl,hs⟩ := mem_filter.mp hn
  have l : n ≤ top r := Nat.le_of_lt_succ (mem_range.mp hl)
  obtain ⟨c,a,b,d,f,e,g⟩ := necessary hr (l.trans_lt (top_lt hr)) hs
  refine mem_image.mpr ⟨(c,a,b,d,f),mem_filter.mpr ⟨?_,g⟩,e.symm⟩
  simp only [box,mem_product,mem_range]
  unfold value at e
  unfold bill at g
  refine ⟨by omega,cut hr hrt l (by decide) (by decide) (by decide) (by omega),
    cut hr hrt l (by decide) (by decide) (by decide) (by omega),
    cut hr hrt l (by decide) (by decide) (by decide) (by omega),?_⟩
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le (show 0<6^r from Nat.pow_pos (by decide))).mpr
  rw [mul_comm]
  omega

lemma f_bound (r : ℕ) : ((top r/6^r+1 : ℕ):ℚ) ≤ 2*(61/60:ℚ)^r := by
  have h : ((top r/6^r:ℕ) :ℚ)*6^r ≤ (top r : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (top r) (6^r)
  have h' : ((top r/6^r:ℕ):ℚ) ≤ (61/60:ℚ)^r := by
    rw [show (61/60:ℚ)=(61/10)/6 by norm_num,div_pow,le_div_iff₀ (by positivity)]
    exact h.trans (top_le _)
  have j : (1:ℚ) ≤ (61/60:ℚ)^r := one_le_pow₀ (by norm_num)
  rw [Nat.cast_add,Nat.cast_one]
  linarith

#print axioms raw_count
end
end Erdos1107.Cost
