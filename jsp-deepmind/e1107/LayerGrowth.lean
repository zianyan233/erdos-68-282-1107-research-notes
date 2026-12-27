import TwistedCorner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
/-! BB：两次平移平均以及最小增长子表。 -/
noncomputable section
namespace Erdos1107.Layer
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Petridis 给出两次同号平移的界；B 不必有小倍增。 -/
theorem minSet (A B : Finset G) (hA : A.Nonempty) :
    ∃ S ⊆ A, S.Nonempty ∧
    (#(S+B+B) : ℝ) ≤ ((#(A+B) : ℝ)/#A)^2 * #S := by
  have ha : A ∈ A.powerset.erase ∅ := mem_erase_of_ne_of_mem hA.ne_empty (mem_powerset_self A)
  obtain ⟨S,hs,hmin⟩ :=
    exists_min_image (A.powerset.erase ∅) (fun s => (#(s+B):ℝ)/#s) ⟨A,ha⟩
  rw [mem_erase,mem_powerset,← nonempty_iff_ne_empty] at hs
  have hp : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr hs.1
  have h (T : Finset G) (ht : T ⊆ S) : #(S+B) * #T ≤ #(T+B) * #S := by
    rcases T.eq_empty_or_nonempty with rfl|ht'
    · simp
    have hz := hmin T (mem_erase_of_ne_of_mem ht'.ne_empty (mem_powerset.mpr (ht.trans hs.2)))
    have hq : (0:ℝ) < #T := by exact_mod_cast card_pos.mpr ht'
    exact_mod_cast (div_le_div_iff₀ hp hq).mp hz
  refine ⟨S,hs.2,hs.1,?_⟩
  have key := pluennecke_petridis_inequality_add B h
  rw [add_comm B S] at key
  calc
    (#(S+B+B):ℝ) ≤ ((#(S+B):ℝ)/#S)^2 * #S := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,← sq,← mul_pow,div_mul_cancel₀ _ hp.ne',sq]
      exact_mod_cast key
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact pow_le_pow_left₀ (by positivity) (hmin A ha) _

variable [Fintype G]

theorem two_shifts (S B : Finset G) (w R : G → ℝ) :
    (#B : ℝ)^2 * (∑ n ∈ S, (err w R n)^2) ≤ #(S+B+B) * J B w R := by
  have h (b : G) (hb : b ∈ B) (c : G) (hc : c ∈ B) :
      ∑ n ∈ S, (err w R n)^2 ≤ ∑ k ∈ S+B+B, (err w R (k-b-c))^2 := by
    have hi : Function.Injective (fun n : G => n+b+c) := by
      intro n t hn
      exact add_right_cancel (add_right_cancel hn)
    have hs : S.image (fun n => n+b+c) ⊆ S+B+B := by
      intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      exact mem_add.mpr ⟨n+b,mem_add.mpr ⟨n,hn,b,hb,rfl⟩,c,hc,rfl⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (f:=fun k => (err w R (k-b-c))^2) hs (fun _ _ _ => sq_nonneg _))
    rw [sum_image hi.injOn]
    exact sum_congr rfl fun n _ => by rw [show n+b+c-b-c = n by abel]
  calc
    _ = ∑ _b ∈ B, ∑ _c ∈ B, ∑ n ∈ S, (err w R n)^2 := by
      simp only [sum_const,nsmul_eq_mul,sq,mul_assoc]
    _ ≤ ∑ b ∈ B, ∑ c ∈ B, ∑ k ∈ S+B+B, (err w R (k-b-c))^2 :=
      sum_le_sum fun b hb => sum_le_sum (h b hb)
    _ = ∑ k ∈ S+B+B, ∑ b ∈ B, ∑ c ∈ B, (err w R (k-b-c))^2 := by
      simp_rw [sum_comm (s:=B) (t:=S+B+B)]
    _ ≤ ∑ _k ∈ S+B+B, J B w R := sum_le_sum fun k _ => corner B w R k
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- 若 A 每处的平方误差都至少是 M，则 A 与 B 的增长量受层二矩控制。 -/
theorem growth (A B : Finset G) (w R : G → ℝ) (M : ℝ)
    (ha : A.Nonempty) (he : ∀ n ∈ A, M ≤ (err w R n)^2) :
    (#B : ℝ)^2 * M ≤ ((#(A+B):ℝ)/#A)^2 * J B w R := by
  obtain ⟨S,hS,hp,hq⟩ := minSet A B ha
  have hs : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr hp
  have hj : 0 ≤ J B w R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = (#B:ℝ)^2 * (∑ _n ∈ S,M) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (#B:ℝ)^2 * (∑ n ∈ S, (err w R n)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => he n (hS hn)) (sq_nonneg _)
    _ ≤ _ := two_shifts S B w R
    _ ≤ _ := mul_le_mul_of_nonneg_right hq hj
    _ = _ := by ring

#print axioms minSet
#print axioms two_shifts
#print axioms growth
end Erdos1107.Layer
