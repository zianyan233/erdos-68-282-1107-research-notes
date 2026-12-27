import ShortPairs
/-! BS：两端仅用大尺度上界，不引入依赖小尺度的坏常数。 -/
namespace Erdos1107.Short
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction
variable {G : Type*} [CommGroup G]

def recipCap (R : ℕ) (w : ℕ → ℝ) (Z M : ℝ) :=
  ∀ U : Finset ℕ, (∀ u ∈ U, good R u ∧ (u:ℝ) ≤ Z) →
    (∑ u ∈ U, w u / (u:ℝ)) ≤ M

theorem edge {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (hinj : ∀ i j, a i = a j → b i = b j → i = j)
    {R : ℕ} {c : ℕ → G} {g : G} {X T C Z M : ℝ}
    (hX : 0 ≤ X) (hT : 0 ≤ T) (hC : 0 ≤ C) (hZ : T*Z ≤ X)
    (f w : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hv : ∀ i ∈ S, hit R c g X (a i) (b i) ∧ (a i:ℝ) ≤ Z)
    (hcap : cap R c w T X C) (hr : recipCap R f Z M) :
    (∑ i ∈ S, f (a i)*w (b i)) ≤ C*X*M := by
  have hS : ∀ i ∈ S, hit R c g X (a i) (b i) ∧ T ≤ X/(a i:ℝ) := by
    intro i hi
    have h := hv i hi
    refine ⟨h.1,(le_div_iff₀ (Nat.cast_pos.mpr h.1.1.1)).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_left h.2 hT).trans hZ
  refine (fibres S a b hinj hX f w hf hS hcap).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hX)
  apply hr
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact ⟨(hv i hi).1.1,(hv i hi).2⟩

theorem edge_left (S : Finset (ℕ × ℕ)) {R : ℕ} {c : ℕ → G} {g : G}
    {X T C Z M : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) (hC : 0 ≤ C) (hZ : T*Z ≤ X)
    (hv : ∀ p ∈ S, hit R c g X p.1 p.2 ∧ (p.1:ℝ) ≤ Z)
    (hc : cap R c (fun _ => 1) T X C) (hr : recipCap R (fun u => Λ u) Z M) :
    (∑ p ∈ S, Λ p.1) ≤ C*X*M := by
  simpa only [mul_one] using edge S Prod.fst Prod.snd (fun _ _ => Prod.ext)
    hX hT hC hZ (fun u => Λ u) _ (fun _ => vonMangoldt_nonneg) hv hc hr

theorem hit.swap {R : ℕ} {c : ℕ → G} {g : G} {X : ℝ} {a b : ℕ} (h : hit R c g X a b) :
    hit R c g X b a :=
  ⟨h.2.1,h.1,by rw [mul_comm,h.2.2.1],by rw [mul_comm]; exact h.2.2.2⟩

theorem edge_right (S : Finset (ℕ × ℕ)) {R : ℕ} {c : ℕ → G} {g : G}
    {X T C Z M : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) (hC : 0 ≤ C) (hZ : T*Z ≤ X)
    (hv : ∀ p ∈ S, hit R c g X p.1 p.2 ∧ (p.2:ℝ) ≤ Z)
    (hc : cap R c (fun u => Λ u) T X C) (hr : recipCap R (fun _ => 1) Z M) :
    (∑ p ∈ S, Λ p.1) ≤ C*X*M := by
  have hb : ∀ p ∈ S, hit R c g X p.2 p.1 ∧ (p.2:ℝ) ≤ Z :=
    fun p hp => ⟨(hv p hp).1.swap,(hv p hp).2⟩
  simpa only [one_mul] using edge S Prod.snd Prod.fst (fun _ _ h k => Prod.ext k h)
    hX hT hC hZ (fun _ => 1) _ (fun _ => zero_le_one) hb hc hr

#print axioms edge
#print axioms edge_left
#print axioms edge_right
end
end Erdos1107.Short
