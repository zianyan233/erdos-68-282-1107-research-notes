import CoupledSpot
import CoupledHit
namespace E68.Coupled
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000

variable {K N n p : ℕ} {P : Row (Key K)}

def portion (P : Row (Key K)) (n : ℕ) (x : Cell K) :=
  val P x * PowerSeries.coeff (n-x.2) (G x.1)

theorem read_one {B : Poly} {f : Series} (h : B.natDegree ≤ N) (he : N ≤ n) :
    PowerSeries.coeff n ((B:Series)*f) =
      ∑ j ∈ range (N+1), B.coeff j * PowerSeries.coeff (n-j) f := by
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ he)) ?_
  intro i hi hn
  simp only [mem_range] at hn
  rw [coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i),zero_mul]

theorem read_live (hd : ∀ a, (P a).natDegree ≤ N) (hn : N < n) :
    PowerSeries.coeff n (jet G P) = ∑ x ∈ live P N, portion P n x := by
  have h : PowerSeries.coeff n (jet G P) =
      ∑ x ∈ univ ×ˢ range (N+1), portion P n x := by
    rw [jet,map_sum,sum_product]
    apply sum_congr rfl
    intro i _
    exact read_one (hd i) hn.le
  rw [h]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro x hx ho
  have hl : x.2 ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hx).2)
  rw [in_live] at ho
  unfold portion
  by_cases he : height x.1 = 0
  · have h1 : n - x.2 ≠ 0 := by omega
    rw [G,ite_eq_left he,PowerSeries.coeff_one,ite_eq_right h1,mul_zero]
  · have h1 : val P x = 0 := by_contra (fun h1 => ho ⟨hl,he,h1⟩)
    rw [h1,zero_mul]

theorem portion_first {x : Cell K} (hp : N+K < p) (hx : x ∈ live P N) :
    portion P (whenP p x) x = val P x * part (height x.1) (pos x.1) p := by
  have hh := in_live.mp hx
  have h1 := when_exact hp hx
  rw [portion,G,ite_eq_right hh.2.1,F_at]
  have he : whenP p x - x.2 + pos x.1 = height x.1 * p := by
    rw [mul_comm];omega
  rw [atom_plain (Nat.pos_of_ne_zero hh.2.1) he,part]

theorem portion_after {x : Cell K} (hp : N+K < p) (hx : x ∈ live P N)
    (hn : N < n) (hs : n < whenP p x) (hv : regular p (val P x))
    (h : p.Prime) : regular p (portion P n x) := by
  have hh := in_live.mp hx
  have h1 := when_exact hp hx
  rw [portion,G,ite_eq_right hh.2.1,F_at]
  apply hv.mul h
  by_cases e : height x.1 ∣ n-x.2+pos x.1
  · obtain ⟨m,hm⟩ := e
    have hl : m < p := by
      by_contra! hle
      have h2 := Nat.mul_le_mul_left (height x.1) hle
      rw [mul_comm _ p] at h2
      omega
    rw [atom_plain (Nat.pos_of_ne_zero hh.2.1) hm]
    exact regular.part_low h hl _ _
  · rw [atom,ite_eq_right e]
    exact regular.zero h

#print axioms read_live
#print axioms portion_first
#print axioms portion_after
end
end E68.Coupled
