import LaneUpper
import Mathlib.Analysis.Normed.Ring.InfiniteSum
namespace E68.Lane
open Finset PowerSeries E68.Vert E68.Hyper E68.Differences Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

def value (G : Ser) (r : ℝ) := HasSum (fun n => coeff n G) r
def massAt (m : ℕ) (p : ℕ × ℕ) := 1 / (((m+(p.1+1)).factorial:ℝ)^(p.2+1))
def move (m : ℕ) (p : ℕ × ℕ) := (p.1-(m+1),p.2-1)
def slab (m n : ℕ) :=
  ((grid n).filter (fun p => m < p.1)).image (move m)

variable {m x : ℕ}
theorem all_atoms (hm : 1 ≤ m) : HasSum (massAt m) (resid m 0) := by
  have h (i : ℕ) : HasSum (fun k => massAt m (i,k)) (1/(((m+(i+1)).factorial:ℝ)-1)) := by
    have hh := row (m+i-1)
    simp only [base,show m+i-1+2=m+(i+1) by omega] at hh
    exact hh
  have hs : Summable (massAt m) := by
    apply (summable_prod_of_nonneg (by intro p;change 0 ≤ massAt m p;unfold massAt;positivity)).mpr
    refine ⟨fun i => (h i).summable,?_⟩
    simpa only [fun i => (h i).tsum_eq] using (shifted hm)
  have he : (∑' p, massAt m p) = resid m 0 := by
    rw [hs.tsum_prod,res_init]
    exact tsum_congr fun i => (h i).tsum_eq
  rw [←he];exact hs.hasSum

theorem covering (hm : 1 ≤ m) (hx : 1 < x) :
    Tendsto (fun n : ℕ => slab m (x^n)) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro i j hij
    apply image_mono
    rintro ⟨b,k⟩ h
    simp only [mem_filter,mem_grid] at h ⊢
    exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.trans (Nat.pow_le_pow_right hx.le hij)⟩,h.2⟩
  · rintro ⟨i,j⟩
    let t := (m+(i+1)).factorial^(j+1)
    refine ⟨t,mem_image.mpr ⟨(m+(i+1),j+1),?_,?_⟩⟩
    · rw [mem_filter,mem_grid]
      exact ⟨⟨by omega,by omega,(Nat.lt_pow_self hx (n:=t)).le⟩,by dsimp;omega⟩
    · simp [move,show m+(i+1)-(m+1) = i by omega]

theorem patch (m x : ℕ) (hx : 1 ≤ x) (n : ℕ) :
    ∑ i ∈ range (n+1), coeff i (form m x) = ∑ p ∈ slab m (x^n), massAt m p := by
  have hi : Set.InjOn (move m) (↑((grid (x^n)).filter (fun p => m < p.1))) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
    simp only [mem_coe,mem_filter,mem_grid,move,Prod.mk.injEq] at *
    omega
  have h0 : box m x 0 = 0 := by
    have he : Bins.group m x 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j⟩ h
      simp [Bins.group,mem_grid] at h;omega
    simp [box,he]
  have ht (i) : coeff i (form m x) = box m x i := by
    cases i
    · rw [form,coeff_zero_X_mul,h0]
    · exact entry _ _ _
  simp_rw [ht]
  rw [slab,sum_image hi]
  apply (Bins.level (m:=m) hx n).trans
  apply sum_congr rfl
  rintro ⟨a,b⟩ h
  simp only [mem_filter,mem_grid] at h
  simp [massAt,move,atom,show m+(a-(m+1)+1)=a by omega,
    show b-1+1=b by omega,one_div]

theorem real_bins (hm : 1 ≤ m) (hx : 1 < x) : value (form m x) (resid m 0) := by
  have hh (n : ℕ) : 0 ≤ coeff n (form m x) := by
    cases n with
    | zero => rw [form,coeff_zero_X_mul]
    | succ n =>
      rw [entry,box]
      exact sum_nonneg (fun p _ => by unfold atom;positivity)
  apply (hasSum_iff_tendsto_nat_of_nonneg hh _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [patch m x hx.le]
  exact (all_atoms hm).comp (covering hm hx)

#print axioms real_bins
#print axioms all_atoms
#print axioms covering
#print axioms patch
end
end E68.Lane
