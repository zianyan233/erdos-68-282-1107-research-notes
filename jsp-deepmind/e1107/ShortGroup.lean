import ShortConstants
import MixedTwist
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Pi
open scoped Classical
open Finset Nat

/-! BS：全体三次类与 B 的全单位群。 -/
namespace Erdos1107.Short
noncomputable section
open Flex.Mixed

def indices (B Q : ℕ) : Finset ℕ :=
  Q.primeFactors.filter fun p => (¬p∣B) ∧ p%3=1

lemma selected {B Q : ℕ} (p : ↥(indices B Q)) :
    p.val.Prime ∧ p.val ∣ Q :=
  let e := Nat.mem_primeFactors.mp (mem_filter.mp p.property).1
  ⟨e.1,e.2.1⟩

instance primeNeZero {B Q : ℕ} (p : ↥(indices B Q)) : NeZero p.val :=
  ⟨(selected p).1.ne_zero⟩

abbrev cubeCosets (p : ℕ) := (ZMod p)ˣ ⧸ (powMonoidHom 3).range
abbrev classes (B Q : ℕ) :=
  (ZMod B)ˣ × ((p : ↥(indices B Q)) → cubeCosets p.val)

def unit (b a : ℕ) : (ZMod b)ˣ :=
  if h : a.Coprime b then ZMod.unitOfCoprime a h else 1

theorem unit_val {a b : ℕ} (ha : a.Coprime b) : (unit b a : ZMod b) = a := by
  rw [unit,dite_eq_left ha,ZMod.coe_unitOfCoprime]

theorem unit_mul {a b y : ℕ} (ha : a.Coprime b) (hy : y.Coprime b) :
    unit b (a*y) = unit b a * unit b y := by
  apply Units.ext
  rw [unit_val (coprime_mul_iff_left.mpr ⟨ha,hy⟩),Units.val_mul,
    unit_val ha,unit_val hy,Nat.cast_mul]

def cls (B Q a : ℕ) : classes B Q :=
  (unit B a,fun p => QuotientGroup.mk (unit p.val a))

theorem cls_mul {B Q a y : ℕ} (ha : good (B*Q) a) (hy : good (B*Q) y) :
    cls B Q (a*y) = cls B Q a * cls B Q y := by
  obtain ⟨a1,a2⟩ := coprime_mul_iff_right.mp ha.2
  obtain ⟨y1,y2⟩ := coprime_mul_iff_right.mp hy.2
  refine Prod.ext (unit_mul a1 y1) ?_
  funext p
  change (QuotientGroup.mk (unit p.val (a*y)) : cubeCosets p.val) =
    QuotientGroup.mk (unit p.val a) * QuotientGroup.mk (unit p.val y)
  rw [unit_mul (a2.of_dvd_right (selected p).2) (y2.of_dvd_right (selected p).2),
    QuotientGroup.mk_mul]

theorem quotient_lift {p a u : ℕ} [NeZero p] (ha : a.Coprime p) (hu : u.Coprime p)
    (he : (QuotientGroup.mk (unit p a) : cubeCosets p) = QuotientGroup.mk (unit p u)) :
    ∃ v : ℕ, a*v^3 ≡ u [MOD p] := by
  obtain ⟨v,hv⟩ := QuotientGroup.eq.mp he
  have h : unit p a * v^3 = unit p u := by
    rw [←powMonoidHom_apply,hv,mul_inv_cancel_left]
  refine ⟨(v:ZMod p).val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  have h' := congrArg (fun z : (ZMod p)ˣ => (z:ZMod p)) h
  simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,
    Units.val_mul,Units.val_pow_eq_pow_val,unit_val ha,unit_val hu] using h'

theorem short_classes_of_cover {B Q L : ℕ} (hQ : 0 < Q) {Y : ℝ} (hy : Y ≤ L)
    (h : ∀ g, short (B*Q) (cls B Q) g Y) : short_classes B Q L := by
  intro u hu
  obtain ⟨a,⟨ha,hc⟩,he,hl⟩ := h (1,(cls B Q u).2)
  obtain ⟨hB,hA⟩ := coprime_mul_iff_right.mp hc
  refine ⟨a,ha,Nat.cast_le.mp (hl.trans hy),?_,hA,?_⟩
  · have he' : unit B a = 1 := congrArg Prod.fst he
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [←unit_val hB,he',Units.val_one,Nat.cast_one]
  · intro p hp pd pn pr
    let t : ↥(indices B Q) :=
      ⟨p,mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hp,pd,hQ.ne'⟩,pn,pr⟩⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    exact quotient_lift (hA.of_dvd_right pd) (hu.of_dvd_right pd)
      (congrFun (congrArg Prod.snd he) t)

#print axioms cls_mul
#print axioms quotient_lift
#print axioms short_classes_of_cover
end
end Erdos1107.Short
