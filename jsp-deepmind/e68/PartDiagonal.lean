import PartSign
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace E68.Part
open Finset Classical
noncomputable section
set_option maxHeartbeats 1100000

def term (p q : ℚ) (I : Finset ℕ) : ℚ := (-1:ℚ)^I.card*(p+q*I.card)*w I
def col (p q : ℚ) (n : ℕ) := coef p q n n
def diag (p q : ℚ) (N : ℕ) := ∑ j ∈ range (N+1), col p q j

theorem above_eq {n k : ℕ} (hk : k ≤ n) (hu : n < tri (k+1)) (p q : ℚ) :
    col p q n = coef p q n k := by
  rw [col,coef,coef]
  symm
  apply sum_subset (range_mono (by omega))
  intro j hj he
  have hh : k+1 ≤ j := by simp at he;omega
  rw [top,empty_above (lt_of_lt_of_le hu (tri_mono.monotone hh))]
  ring

theorem col_sign {n k : ℕ} (hk : 1 ≤ k) (hn : tri k ≤ n) (hu : n < tri (k+1))
    {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) : 0 < (-1:ℚ)^k*col p q n := by
  rw [above_eq ((tri_mono.id_le k).trans hn) hu]
  exact sign_strict hp hq hk hn

theorem cell {N n k : ℕ} (hn : n ≤ N) :
    (((Icc 2 N).powerset.filter (fun I => total I = n)).filter
       (fun I => I.card = k)) = family n k 1 := by
  ext I
  rw [mem_filter,mem_filter,mem_powerset,member]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h3,h2,fun t ht => (mem_Icc.mp (h1 ht)).1,fun x h2 h1 => by omega⟩
  · intro hi
    refine ⟨⟨?_,hi.2.1⟩,hi.1⟩
    intro t ht
    have hx : t ≤ total I := single_le_sum (f:=fun j => j) (fun _ _ => Nat.zero_le _) ht
    exact mem_Icc.mpr ⟨hi.2.2.1 t ht,hx.trans (hi.2.1.le.trans hn)⟩

theorem col_eq {N n : ℕ} (hn : n ≤ N) (p q : ℚ) :
    col p q n = ∑ I ∈ (Icc 2 N).powerset with total I = n, term p q I := by
  let s := (Icc 2 N).powerset.filter (fun I => total I = n)
  have hf : ∀ I ∈ s, I.card ∈ range (n+1) := by
    intro I hi
    have ht := member.mp (show I ∈ family n I.card 1 from by
      rw [← cell hn]; exact mem_filter.mpr ⟨hi,rfl⟩)
    exact mem_range.mpr (Nat.lt_succ_of_le ((tri_mono.id_le I.card).trans (shortest ht)))
  rw [← sum_fiberwise_of_maps_to hf,col,coef]
  apply sum_congr rfl
  intro k hk
  unfold s
  rw [cell hn,top,A,weight,mul_sum,mul_sum]
  apply sum_congr rfl
  intro I hi
  rw [term,(member.mp hi).1]
  ring

theorem diag_eq (N : ℕ) (p q : ℚ) :
    diag p q N = ∑ I ∈ (Icc 2 N).powerset with total I ≤ N, term p q I := by
  have hh : ((Icc 2 N).powerset.filter (fun I => total I ≤ N)) =
      ((Icc 2 N).powerset.filter (fun I => total I ∈ range (N+1))) := by
    ext I;simp
  rw [diag,hh,← sum_fiberwise_eq_sum_filter]
  exact sum_congr rfl (fun n hn => col_eq (Nat.le_of_lt_succ (mem_range.mp hn)) p q)

theorem integral_at {I : Finset ℕ} {n : ℕ} (hn : total I ≤ n) (p q : ℤ) :
    ∃ z : ℤ, (n.factorial:ℚ)*term p q I = z := by
  have hd : (∏ i ∈ I,i.factorial) ∣ n.factorial :=
    (Nat.prod_factorial_dvd_factorial_sum I (fun i => i)).trans (Nat.factorial_dvd_factorial hn)
  obtain ⟨a,ha⟩ := hd
  refine ⟨(-1:ℤ)^I.card*(p+q*I.card)*a,?_⟩
  rw [term,w,prod_div_distrib,prod_const_one,ha]
  push_cast
  field_simp

theorem diag_integer (N : ℕ) (p q : ℤ) :
    ∃ z : ℤ, (N.factorial:ℚ)*diag p q N = z := by
  rw [diag_eq,mul_sum]
  let s := (Icc 2 N).powerset.filter (fun I => total I ≤ N)
  have he : ∀ I ∈ s, ∃ z : ℤ, (N.factorial:ℚ)*term p q I = z :=
    fun I hi => integral_at (mem_filter.mp hi).2 p q
  choose! z hz using he
  refine ⟨∑ I ∈ s,z I,?_⟩
  rw [Int.cast_sum]; exact sum_congr rfl hz

end
#print axioms col_sign
#print axioms diag_eq
#print axioms diag_integer
end E68.Part
