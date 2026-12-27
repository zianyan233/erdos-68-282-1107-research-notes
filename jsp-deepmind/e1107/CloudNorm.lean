import CloudSperner
import CloudRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! BD §3：Eisenstein 范数排除。同一整数投影给频率/行互补计数与三值反集中。 -/
namespace Erdos1107.Cloud
open Finset
variable {ι : Type*} [Fintype ι]

def A (x : Fin 3) : ℤ := 1-x.val
def B (x : Fin 3) : ℤ := if x = 0 then 0 else if x=1 then 1 else -1
def coord (f : Fin 3 → ℤ) (v : Row ι) (k : ι → ℤ) := ∑ i, f (v i)*k i
def exactRow (v : Row ι) (k : ι → ℤ) := coord A v k=0 ∧ coord B v k=0
def norm (x y : ℤ) := x^2-x*y+y^2
lemma A_inj (x y : Fin 3) (h : A x=A y) : x=y := by unfold A at h; omega

theorem norm_pos {x y : ℤ} (h : ¬(x=0 ∧ y=0)) : 0<norm x y := by
  unfold norm
  by_cases hx : x=0
  · have hy : y≠0 := fun e => h ⟨hx,e⟩
    nlinarith [sq_pos_of_ne_zero hy]
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (x-y)]

lemma norm_le {x y D : ℤ} (hx : |x| ≤ D) (hy : |y| ≤ D) (hd : |x-y| ≤ D) :
    norm x y ≤ D^2 := by
  have q {z : ℤ} (h : |z| ≤ D) : z^2 ≤ D^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  unfold norm
  rcases le_total x 0 with h|h <;> rcases le_total y 0 with e|e
  · rcases le_total x y with l|l
    · nlinarith [q hx,mul_nonneg_of_nonpos_of_nonpos e (sub_nonpos.mpr l)]
    · nlinarith [q hy,mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr l)]
  · nlinarith [q hd,mul_nonpos_of_nonpos_of_nonneg h e]
  · nlinarith [q hd,mul_nonpos_of_nonneg_of_nonpos h e]
  · rcases le_total x y with l|l
    · nlinarith [q hy,mul_nonneg h (sub_nonneg.mpr l)]
    · nlinarith [q hx,mul_nonneg e (sub_nonneg.mpr l)]

theorem row_height (v : Row ι) {k : ι → ℤ} {T : ℤ} (ht : ∀ i, |k i|≤T) :
    norm (coord A v k) (coord B v k) ≤ ((Fintype.card ι : ℤ)*T)^2 := by
  have small (f : Fin 3 → ℤ) (hf : ∀ x, |f x| ≤ 1) :
      |coord f v k| ≤ (Fintype.card ι : ℤ)*T := by
    unfold coord
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i : ι, T := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hf _)) (ht i)
      _ = _ := by simp
  apply norm_le (small A (by decide)) (small B (by decide))
  have he : coord A v k - coord B v k = coord (fun x => A x-B x) v k := by
    simp only [coord,sub_mul,sum_sub_distrib]
  rw [he]
  exact small _ (by decide)

theorem norm_mod {p : ℕ} {w : ZMod p} (hw : w^2+w+1=0)
    (v : Row ι) (k : ι → ℤ)
    (hz : (∑ i, w^(v i).val*(k i : ZMod p))=0) :
    (p : ℤ) ∣ norm (coord A v k) (coord B v k) := by
  have hw' (x : Fin 3) : w^x.val = (A x : ZMod p)+w*(B x : ZMod p) := by
    fin_cases x <;> norm_num [A,B]
    linear_combination hw
  have h : (coord A v k : ZMod p)+w*(coord B v k : ZMod p)=0 := by
    simp_rw [hw',add_mul,mul_assoc w,sum_add_distrib,← mul_sum] at hz
    simpa [coord] using hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold norm
  push_cast
  generalize (coord A v k : ZMod p)=a, (coord B v k : ZMod p)=b at *
  linear_combination (a-b-w*b)*h + b^2*hw

variable [DecidableEq ι]

theorem row_atom {n : ℕ} (hn : Fintype.card ι=2*n) (k : ι → ℤ) (hk : ∀ i, k i≠0)
    (X : Finset (Row ι)) (hX : ∀ v ∈ X, exactRow v k) :
    (2*n+1)*X.card^2 ≤ (3^(2*n))^2 := by
  apply even_atom n hn (fun i x => A x*k i) _ 0
  · exact fun v hv => (hX v hv).1
  · exact fun i x y h => A_inj x y (mul_right_cancel₀ (hk i) h)

omit [DecidableEq ι] in
theorem row_split (X : Finset (Row ι)) (Y : Finset (ι → ℤ))
    {T : ℕ} (ht : ∀ i, (Y.image fun k => k i).card ≤ 2*T)
    (h : ∀ v ∈ X, ∀ k ∈ Y, exactRow v k) :
    ∃ r s : ℕ, r+s=Fintype.card ι ∧ X.card ≤ 3^r ∧ Y.card ≤ (2*T)^s := by
  rw [← card_univ]
  apply dot_counts univ X Y (fun v i => A (v i)) (fun k i => k i)
  · exact fun _ _ _ _ e => funext fun i => A_inj _ _ (e i (mem_univ _))
  · exact fun _ _ _ _ e => funext fun i => e i (mem_univ _)
  · intro i _
    have h' : X.image (fun v => A (v i)) ⊆ (univ.image A) := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem A (mem_univ _)
    exact (card_le_card h').trans (card_image_le.trans (by simp))
  · exact fun i _ => ht i
  · exact fun v hv k hk => (h v hv k hk).1

#print axioms norm_pos
#print axioms row_height
#print axioms norm_mod
#print axioms row_atom
#print axioms row_split
end Erdos1107.Cloud
