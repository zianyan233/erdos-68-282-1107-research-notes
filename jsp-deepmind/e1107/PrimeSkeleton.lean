import Local
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Fin
open Nat Finset
open scoped Pointwise
namespace Erdos1107.Template

variable {p : ℕ} [Fact p.Prime]

def values (r : ℕ) (a : ZMod p) : Finset (ZMod p) :=
  univ.image fun x : ZMod p => a*x^r

noncomputable def width (p r : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card (powMonoidHom (α:=(ZMod p)ˣ) r).range

lemma gap_width {r : ℕ} (hr : 0<r) :
    (p-1≤r*width p r) ∧ (¬r ∣ p-1 → p-1≤(r-1)*width p r) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let f := powMonoidHom (α:=(ZMod p)ˣ) r
  have he : Nat.card f.ker*width p r = p-1 := by
    have e := Subgroup.card_ker_mul_card_range f
    rw [Nat.card_eq_fintype_card (α:=(ZMod p)ˣ),ZMod.card_units] at e
    exact e
  have h1 : Nat.card f.ker ≤ r := by
    have hEq : f.ker = rootsOfUnity r (ZMod p) := by
      ext x
      exact Iff.rfl
    rw [hEq]
    exact card_rootsOfUnity _ _
  refine ⟨he.symm.le.trans (Nat.mul_le_mul_right _ h1),fun h => ?_⟩
  have hn : Nat.card f.ker ≠ r := by
    intro eq; rw [eq] at he
    exact h ⟨_,he.symm⟩
  exact he.symm.le.trans (Nat.mul_le_mul_right _ (by omega))

lemma values_card {r : ℕ} (hr : 0<r) {a : ZMod p} (ha : a≠0) :
    width p r+1 ≤ (values r a).card := by
  classical
  let f := powMonoidHom (α:=(ZMod p)ˣ) r
  let g : f.range → ZMod p := fun y => a * (y.val : ZMod p)
  have hi : Function.Injective g := by
    intro x y h
    exact Subtype.ext (Units.ext (mul_left_cancel₀ ha h))
  let T := univ.image g
  have ht : T.card=width p r := by
    dsimp [T,width]
    rw [card_image_iff.mpr hi.injOn,Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm
  have h0 : (0:ZMod p) ∉ T := by
    intro h
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    exact (mul_ne_zero ha x.val.ne_zero) hx
  have hsub : insert (0:ZMod p) T ⊆ values r a := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact mem_image.mpr ⟨0,mem_univ _,by rw [zero_pow hr.ne',mul_zero]⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp x.property
    refine mem_image.mpr ⟨↑z,mem_univ _,?_⟩
    dsimp [g]
    rw [←hz]
    simp [f]
  simpa only [card_insert_of_notMem h0,ht] using card_le_card hsub

def pures (p r : ℕ) [Fact p.Prime] : ℕ → Finset (ZMod p)
  | 0 => {0}
  | k+1 => values r 1 + pures p r k

lemma pures_lower (r : ℕ) (hr : 0<r) (k : ℕ) :
    (pures p r k).Nonempty ∧ min p (k*width p r+1) ≤ (pures p r k).card := by
  have pp : p.Prime := Fact.out
  induction k with
  | zero => simp [pures]
  | succ k ih =>
    have hc := values_card (p:=p) hr (one_ne_zero : (1:ZMod p)≠0)
    have hv : (values r (1:ZMod p)).Nonempty := card_pos.mp (by omega)
    rw [pures]
    refine ⟨add_nonempty.mpr ⟨hv,ih.1⟩,?_⟩
    refine le_trans ?_ (ZMod.cauchy_davenport pp hv ih.1)
    rw [Nat.succ_mul]
    have := ih.2
    omega

lemma pures_mem {r k : ℕ} {y : ZMod p} (hy : y ∈ pures p r k) :
    ∃ x : Fin k → ℕ, ((∑ i, x i ^ r : ℕ) : ZMod p) = y := by
  induction k generalizing y with
  | zero =>
    rw [pures,mem_singleton] at hy
    exact ⟨fun _ => 0, by simp [hy]⟩
  | succ k ih =>
    rw [pures] at hy
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx⟩ := ih hw
    refine ⟨Fin.cons z.val x,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,
      one_mul]
    exact congrArg (z^r+·) hx

theorem general_skeleton {r b : ℕ} (hr : 0<r) (hbr : p ∣ b → ¬r ∣ p-1)
    (n : ℕ) :
    ∃ (x : Fin (r-1) → ℕ) (z : ℕ),
      1+(∑ i, x i ^ r)+b^(r+1)*z^r ≡ n [MOD p] := by
  have pp : p.Prime := Fact.out
  let a := (b:ZMod p)^(r+1)
  have hg := gap_width (p:=p) hr
  have hl := pures_lower (p:=p) r hr (r-1)
  have hv : (values r a).Nonempty := ⟨a*0^r,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have hu : pures p r (r-1) + values r a = univ := by
    apply eq_univ_of_card
    refine le_antisymm (card_le_univ _) ?_
    rw [ZMod.card]
    refine le_trans ?_ (ZMod.cauchy_davenport pp hl.1 hv)
    have hc := hl.2
    by_cases ha : a=0
    · have hp : p ∣ b := (ZMod.natCast_eq_zero_iff _ _).mp (eq_zero_of_pow_eq_zero ha)
      have h1 := hg.2 (hbr hp)
      have h2 := card_pos.mpr hv
      omega
    · have h1 := values_card hr ha
      have h2 := hg.1
      have h3 : r*width p r=(r-1)*width p r+width p r := by
        rw [←Nat.succ_mul,show (r-1).succ=r by omega]
      omega
  have hm : (n:ZMod p)-1 ∈ pures p r (r-1) + values r a := hu.symm ▸ mem_univ _
  obtain ⟨y,hy,z,hz,he⟩ := mem_add.mp hm
  obtain ⟨x,hx⟩ := pures_mem hy
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  refine ⟨x,w.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,hx,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    ZMod.natCast_zmod_val,add_assoc]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp he.symm).symm

theorem prime_skeleton {r b : ℕ} (hr : 0<r) (hb : b.Prime) (hbr : ¬r ∣ b-1)
    (n : ℕ) :
    ∃ (x : Fin (r-1) → ℕ) (z : ℕ),
      1+(∑ i, x i ^ r)+b^(r+1)*z^r ≡ n [MOD p] := by
  refine general_skeleton hr (fun hp => ?_) n
  have pp : p.Prime := Fact.out
  rwa [(prime_dvd_prime_iff_eq pp hb).mp hp]
#print axioms general_skeleton
#print axioms prime_skeleton
end Erdos1107.Template
