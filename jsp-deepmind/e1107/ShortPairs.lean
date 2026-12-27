import ShortHarmonic
/-! BS：按一个因子的类分纤维；另一因子的计数不假定两者独立。 -/
namespace Erdos1107.Short
noncomputable section
open Finset
open scoped Classical ArithmeticFunction
variable {G : Type*} [Group G]

def good (R u : ℕ) := 0 < u ∧ u.Coprime R

def cap (R : ℕ) (c : ℕ → G) (w : ℕ → ℝ) (T X C : ℝ) : Prop :=
  ∀ h : G, ∀ y : ℝ, T ≤ y → y ≤ X → ∀ U : Finset ℕ,
    (∀ u ∈ U, good R u ∧ c u = h ∧ (u:ℝ) ≤ y) → ∑ u ∈ U, w u ≤ C*y

def hit (R : ℕ) (c : ℕ → G) (g : G) (X : ℝ) (u v : ℕ) :=
  good R u ∧ good R v ∧ c u*c v = g ∧ (u:ℝ)*v ≤ X

def short (R : ℕ) (c : ℕ → G) (g : G) (Y : ℝ) :=
  ∃ m, good R m ∧ c m = g ∧ (m:ℝ) ≤ Y

theorem diameter {R : ℕ} {c : ℕ → G} {g : G} {X Y : ℝ} (hY : 0 < Y)
    (hc : ∀ u v, good R u → good R v → c (u*v) = c u*c v)
    (hne : ¬ short R c g Y)
    {a b v : ℕ} (ha : good R a) (he : c a = c b) (hv : hit R c g X b v) :
    Real.log b - Real.log a ≤ Real.log X - Real.log Y := by
  have h1 : Y < (a:ℝ)*v := by
    by_contra! H
    apply hne
    refine ⟨a*v,⟨Nat.mul_pos ha.1 hv.2.1.1,Nat.coprime_mul_iff_left.mpr ⟨ha.2,hv.2.1.2⟩⟩,
      ?_, by simpa only [Nat.cast_mul] using H⟩
    rw [hc a v ha hv.2.1,he,hv.2.2.1]
  have ha' : (0:ℝ) < a := by exact_mod_cast ha.1
  have hb' : (0:ℝ) < b := by exact_mod_cast hv.1.1
  have hv' : (0:ℝ) < v := by exact_mod_cast hv.2.1.1
  have h2 := Real.log_le_log (mul_pos hb' hv') hv.2.2.2
  have h3 := Real.log_le_log hY h1.le
  rw [Real.log_mul hb'.ne' hv'.ne'] at h2
  rw [Real.log_mul ha'.ne' hv'.ne'] at h3
  linarith only [h2,h3]

theorem fibres {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (hinj : ∀ i j, a i = a j → b i = b j → i = j)
    {R : ℕ} {c : ℕ → G} {g : G} {X T C : ℝ} (hX : 0 ≤ X)
    (f w : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hv : ∀ i ∈ S, hit R c g X (a i) (b i) ∧ T ≤ X / (a i:ℝ))
    (hcap : cap R c w T X C) :
    (∑ i ∈ S, f (a i)*w (b i)) ≤ (C*X)*(∑ u ∈ S.image a, f u / (u:ℝ)) := by
  rw [←sum_fiberwise_of_maps_to (t := S.image a) (g := a)
    (fun i hi => mem_image_of_mem a hi), mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  let F := S.filter (fun j => a j = a i)
  have ha : (1:ℝ) ≤ a i := by exact_mod_cast (hv i hi).1.1.1
  have hp : (0:ℝ) < a i := by linarith
  have hF : ∀ j ∈ F, a j = a i := fun j hj => (mem_filter.mp hj).2
  have ht : X / (a i:ℝ) ≤ X := div_le_self hX ha
  have hb : ∀ v ∈ F.image b, good R v ∧ c v = (c (a i))⁻¹*g ∧ (v:ℝ) ≤ X / (a i:ℝ) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
    have h := (hv j (mem_filter.mp hj).1).1
    rw [hF j hj] at h
    exact ⟨h.2.1,by rw [←h.2.2.1,inv_mul_cancel_left],
      (le_div_iff₀' hp).mpr h.2.2.2⟩
  have hc := hcap _ _ (hv i hi).2 ht _ hb
  rw [sum_image (by
    intro j hj k hk he
    exact hinj j k ((hF j hj).trans (hF k hk).symm) he)] at hc
  calc
    _ = f (a i) * (∑ j ∈ F, w (b j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [hF j hj]
    _ ≤ f (a i)*(C*(X/(a i:ℝ))) := mul_le_mul_of_nonneg_left hc (hf _)
    _ = _ := by ring

#print axioms diameter
#print axioms fibres
end
end Erdos1107.Short
