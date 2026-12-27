import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! BD §3：三值随机和的显式反集中。每坐标先排除一值，余两值作有向子集。 -/
namespace Erdos1107.Cloud
open Finset

def skip (x : Fin 3) (b : Bool) := x + (if b then 1 else 2)
def last (e x : Fin 3) := -(e+x)
lemma skip_ne : ∀ (x : Fin 3) (b : Bool), skip x b ≠ x := by decide
lemma skip_inj : ∀ (x : Fin 3) (b c : Bool), skip x b=skip x c → b=c := by decide
lemma last_eq : ∀ e x y : Fin 3, e≠x → e≠y → x≠y → last e x=y := by decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Row (ι : Type*) := ι → Fin 3
abbrev Masked (ι : Type*) := Row ι × (ι → Bool)

def omitRow (p : Masked ι) : Row ι := fun i => skip (p.1 i) (p.2 i)
def upSet (g : ι → Fin 3 → ℤ) (p : Masked ι) : Finset ι :=
  univ.filter fun i => g i (last (omitRow p i) (p.1 i)) < g i (p.1 i)

omit [DecidableEq ι] in
lemma comparable {g : ι → Fin 3 → ℤ} (hg : ∀ i, Function.Injective (g i))
    {p q : Masked ι} (he : omitRow p=omitRow q)
    (hs : (∑ i, g i (p.1 i))=∑ i, g i (q.1 i)) (hu : upSet g p ⊆ upSet g q) : p=q := by
  have h (i : ι) (_ : i ∈ (univ : Finset ι)) : g i (p.1 i) ≤ g i (q.1 i) := by
    by_contra! hgt
    have hp : omitRow p i≠p.1 i := skip_ne _ _
    have hq : omitRow q i≠q.1 i := skip_ne _ _
    have hn : p.1 i≠q.1 i := by intro e; rw [e] at hgt; exact lt_irrefl _ hgt
    have h1 := last_eq _ _ _ hp (he.symm ▸ hq) hn
    have h2 := last_eq _ _ _ hq (he ▸ hp) hn.symm
    have h3 : i ∈ upSet g p := mem_filter.mpr ⟨mem_univ _,by rw [h1]; exact hgt⟩
    have h4 := (mem_filter.mp (hu h3)).2
    rw [h2] at h4
    exact (not_lt_of_ge hgt.le) h4
  have hd : p.1=q.1 := funext fun i => hg i ((sum_eq_sum_iff_of_le h).mp hs i (mem_univ _))
  refine Prod.ext hd (funext fun i => skip_inj (q.1 i) _ _ ?_)
  have h0 := congrFun he i
  unfold omitRow at h0
  rw [hd] at h0
  exact h0

theorem small_fibre (g : ι → Fin 3 → ℤ) (hg : ∀ i, Function.Injective (g i))
    (t : ℤ) (X : Finset (Row ι)) (hX : ∀ x ∈ X, ∑ i, g i (x i)=t)
    (e : Row ι) :
    ((X ×ˢ (univ : Finset (ι → Bool))).filter fun p => omitRow p=e).card ≤
      (Fintype.card ι).choose (Fintype.card ι/2) := by
  let S := (X ×ˢ (univ : Finset (ι → Bool))).filter fun p => omitRow p=e
  have cmp {p q : Masked ι} (hp : p ∈ S) (hq : q ∈ S) (hu : upSet g p ⊆ upSet g q) : p=q := by
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
    exact comparable hg (hp2.trans hq2.symm)
      ((hX _ (mem_product.mp hp1).1).trans (hX _ (mem_product.mp hq1).1).symm) hu
  have hi : Set.InjOn (upSet g) S := fun _ hp _ hq he => cmp hp hq (le_of_eq he)
  have hh : IsAntichain (· ⊆ ·) (↑(S.image (upSet g)) : Set (Finset ι)) := by
    intro A hA B hB hn hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hA
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hB
    exact hn (congrArg _ (cmp hp hq hu))
  have h := hh.sperner
  rwa [card_image_of_injOn hi] at h

theorem ternary_atom (g : ι → Fin 3 → ℤ) (hg : ∀ i, Function.Injective (g i))
    (t : ℤ) (X : Finset (Row ι)) (hX : ∀ x ∈ X, ∑ i, g i (x i)=t) :
    X.card*2^(Fintype.card ι) ≤ 3^(Fintype.card ι) * (Fintype.card ι).choose (Fintype.card ι/2) := by
  let S := X ×ˢ (univ : Finset (ι → Bool))
  have h : S.card =
      ∑ e : Row ι, (S.filter fun p => omitRow p=e).card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp
  have h1 := h.le.trans (sum_le_sum (fun e _ => small_fibre g hg t X hX e))
  simpa [S,Row,card_product,Fintype.card_fun,nsmul_eq_mul] using h1

theorem middle (n : ℕ) : (2*n+1)*n.centralBinom^2 ≤ 16^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    calc
      _ = (2*(n+1)+1)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (2*(n+1)+1)*(2*(2*n+1)*n.centralBinom)^2 := by rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ (2*(n+1)+1)*(2*(2*n+1)*n.centralBinom)^2 + 4*((2*n+1)*n.centralBinom^2) :=
            Nat.le_add_right _ _
      _ = (n+1)^2*16*((2*n+1)*n.centralBinom^2) := by ring
      _ ≤ (n+1)^2*16*16^n := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem even_atom (n : ℕ) (hn : Fintype.card ι=2*n)
    (g : ι → Fin 3 → ℤ) (hg : ∀ i, Function.Injective (g i))
    (t : ℤ) (X : Finset (Row ι)) (hX : ∀ x ∈ X, ∑ i, g i (x i)=t) :
    (2*n+1)*X.card^2 ≤ (3^(2*n))^2 := by
  have h := ternary_atom g hg t X hX
  rw [hn,Nat.mul_div_cancel_left _ (by decide : 0<2),← Nat.centralBinom_eq_two_mul_choose] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0<16^n by positivity)
  calc
    _ = (2*n+1)*(X.card*2^(2*n))^2 := by rw [mul_pow, pow_mul, ← pow_mul (2^2) n 2,
          Nat.mul_comm n 2,pow_mul,show ((2:ℕ)^2)^2=16 by decide]; ring
    _ ≤ (2*n+1)*(3^(2*n)*n.centralBinom)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = (3^(2*n))^2*((2*n+1)*n.centralBinom^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (middle n)

#print axioms comparable
#print axioms ternary_atom
#print axioms middle
#print axioms even_atom
end Erdos1107.Cloud
