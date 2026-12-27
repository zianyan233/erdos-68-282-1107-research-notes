import Cost
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 把相同素数的不同幂合并后，再按 2^{-数字和} 计权。 -/
namespace Erdos1107.Cost
open Nat Finset

private lemma group_sum (g : ℕ → ℚ) (N p : ℕ) :
    ∑ i ∈ range (N*p), g i = ∑ j ∈ range N, ∑ d ∈ range p, g (j*p+d) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ n]

private lemma place {p d : ℕ} (hp : 1<p) (hd : d<p) (j : ℕ) :
    s p (j*p+d) = s p j+d := by
  by_cases h : j*p+d=0
  · have : j=0 := by
      have := Nat.le_mul_of_pos_right j (show 0<p by omega)
      omega
    simp [this, show d=0 by omega]
  unfold s
  rw [digits_def' hp (Nat.pos_of_ne_zero h),List.sum_cons,add_comm (j*p) d,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_right _ _ (show 0<p by omega),Nat.div_eq_of_lt hd,zero_add,add_comm]

def half : ℚ := 1/2
def poly (p : ℕ) : ℚ := ∑ i ∈ range p, half^i

lemma weighted (p k : ℕ) (hp : 1<p) :
    ∑ i ∈ range (p^k), half^s p i = (poly p)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ,group_sum,_root_.pow_succ,← ih,Finset.sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    unfold poly
    rw [Finset.mul_sum]
    exact sum_congr rfl fun d hd => by rw [place hp (mem_range.mp hd),pow_add]

lemma poly_le (m : ℕ) : poly m ≤ 2 := by
  have h (i : ℕ) : poly i = 2-2*half^i := by
    induction i with
    | zero => simp [poly]
    | succ i ih =>
      rw [show poly (i+1)=poly i+half^i from sum_range_succ _ i,ih,_root_.pow_succ]
      unfold half
      ring
  rw [h]
  unfold half
  exact sub_le_self _ (by positivity)

abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ
def box (r A B D F : ℕ) : Finset Code :=
  range (r+2) ×ˢ range (2^A) ×ˢ range (3^B) ×ˢ range (5^D) ×ˢ range F

def cost (x : Code) := bill x.1 x.2.1 x.2.2.1 x.2.2.2.1
def read (r : ℕ) (x : Code) := value r x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem mass (r A B D F : ℕ) :
    ∑ x ∈ box r A B D F, half^cost x =
      poly (r+2) * ((3/2:ℚ)^A*((7/4:ℚ)^B*((31/16:ℚ)^D*F))) := by
  have h2 : poly 2 = 3/2 := by norm_num [poly,half,sum_range_succ]
  have h3 : poly 3 = 7/4 := by norm_num [poly,half,sum_range_succ]
  have h5 : poly 5 = 31/16 := by norm_num [poly,half,sum_range_succ]
  rw [← h2,← h3,← h5,← weighted 2 A (by decide),← weighted 3 B (by decide),
      ← weighted 5 D (by decide)]
  simp only [box,sum_product,cost,bill,pow_add,mul_assoc]
  unfold poly
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro i _
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro j _
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro k _
  rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro l _
  rw [Finset.sum_const,card_range,nsmul_eq_mul]
  ring

def eligible (r A B D F : ℕ) := (box r A B D F).filter (fun x => cost x ≤ r+1)

theorem estimate (r A B D F : ℕ) :
    ((eligible r A B D F).card : ℚ) ≤
      2^(r+2) * (3/2:ℚ)^A*(7/4:ℚ)^B*(31/16:ℚ)^D*F := by
  have hh : 0<half := by norm_num [half]
  have hl : half≤1 := by norm_num [half]
  have h : ((eligible r A B D F).card : ℚ)*half^(r+1) ≤
      poly (r+2) * ((3/2:ℚ)^A*((7/4:ℚ)^B*((31/16:ℚ)^D*F))) := by
    rw [← mass]
    calc
      _ = ∑ _x ∈ eligible r A B D F, half^(r+1) := by simp
      _ ≤ ∑ x ∈ eligible r A B D F, half^cost x :=
        Finset.sum_le_sum fun _ hx =>
          pow_le_pow_of_le_one hh.le hl (Finset.mem_filter.mp hx).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => pow_nonneg hh.le _)
  have h' := h.trans (mul_le_mul_of_nonneg_right (poly_le _) (by positivity))
  unfold half at h'
  rw [one_div, inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h'
  refine h'.trans (le_of_eq ?_)
  rw [show r+2=r+1+1 by omega, _root_.pow_succ 2 (r+1)]
  ring

#print axioms weighted
#print axioms mass
#print axioms estimate
end Erdos1107.Cost
