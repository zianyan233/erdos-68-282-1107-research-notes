import Orbit
import Mathlib.NumberTheory.Wilson

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair
set_option maxHeartbeats 800000

theorem width_coprime {i : ℕ} (hi : 2 ≤ i) : (i+1).Coprime (d i) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have he : d i + 1 = i.factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
  have h3 : i < p := by
    by_contra! hm
    have h4 := Nat.dvd_factorial hp.pos hm
    rw [← he] at h4
    exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h4)
  have h4 := Nat.le_of_dvd (by omega : 0 < i+1) h1
  have hn : p = i+1 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have ha := ZMod.wilsons_lemma p
  rw [show p-1=i by omega,← he,Nat.cast_add,Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr h2,zero_add] at ha
  have hb : ((2:ℕ):ZMod p) = 0 := by
    rw [Nat.cast_two,← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]
    exact ha
  have hc := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hb)
  omega

def advance (i : ℕ) (x : ℤ) : ℤ := x + i * (x % d i)
def reverse (i : ℕ) (v : ℤ) : ℤ :=
  v - i * ((↑(i+1:ℕ) : ZMod (d i))⁻¹ * (v:ZMod (d i))).val

theorem cast_advance {i : ℕ} (hi : 2 ≤ i) (x : ℤ) :
    (advance i x : ZMod (d i)) = (↑(i+1:ℕ) : ZMod (d i)) * (x:ZMod (d i)) := by
  have : NeZero (d i) := ⟨(dpos hi).ne'⟩
  rw [advance,← ZMod.val_intCast x,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_one]
  ring

theorem left_cancel {i : ℕ} (hi : 2 ≤ i) (x : ℤ) : reverse i (advance i x) = x := by
  have : NeZero (d i) := ⟨(dpos hi).ne'⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (width_coprime hi)
  rw [reverse,cast_advance hi,← mul_assoc,ZMod.inv_mul_of_unit _ hu,one_mul,
    ZMod.val_intCast,advance,add_sub_cancel_right]

theorem right_cancel {i : ℕ} (hi : 2 ≤ i) (x : ℤ) : advance i (reverse i x) = x := by
  have : NeZero (d i) := ⟨(dpos hi).ne'⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (width_coprime hi)
  let r := ((↑(i+1:ℕ) : ZMod (d i))⁻¹ * (x:ZMod (d i)))
  have he : (↑(i+1:ℕ):ZMod (d i))*r = x := by
    unfold r; rw [← mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]
  have hv : (reverse i x : ZMod (d i)) = r := by
    change ((x - i * (r.val:ℤ):ℤ) : ZMod (d i)) = r
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val,← he,Nat.cast_add,Nat.cast_one]
    ring
  rw [advance,← ZMod.val_intCast,hv]
  exact sub_add_cancel _ _

theorem advance_perm {i : ℕ} (hi : 2 ≤ i) : Function.Bijective (advance i) :=
  ⟨Function.LeftInverse.injective (left_cancel hi),
    Function.RightInverse.surjective (right_cancel hi)⟩

def walk (i : ℕ) : ℕ → ℤ → ℤ
  | 0 => id
  | t+1 => advance (i+t) ∘ walk i t

theorem walk_perm {i : ℕ} (hi : 2 ≤ i) (t : ℕ) : Function.Bijective (walk i t) := by
  induction t with
  | zero => exact Function.bijective_id
  | succ t ih => exact (advance_perm (by omega : 2 ≤ i+t)).comp ih

theorem walk_nat (i t x : ℕ) : walk i t x = go i x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walk,Function.comp_apply,ih,advance,go,tick]
    push_cast
    rfl

#print axioms width_coprime
#print axioms advance_perm
#print axioms walk_perm
#print axioms walk_nat
end E68.Orbit
