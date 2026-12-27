import TorusDual
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def swing (H : I → J → Series) : I ⊕ J → J → Series :=
  Sum.elim H (fun j => Pi.single j (-1))

theorem backward_image {l b : ℕ} (hb : b ≤ l) (H : I → J → Series)
    (a : I → ℚ) (d : J → ℚ)
    (hf : ∀ x : (I ⊕ J) × Fin (b+1) → ℚ,
      (∀ (j : J) (t : Fin (l+1)), ∑ i, cf t.val (factor (swing H) b i j) * x i = 0) →
      (∑ i, (Sum.elim a (-d)) i.1 * x i) = 0) :
    ∃ C : J → Poly, ∃ V : I → Poly,
      (∀ j, (C j).natDegree ≤ l-b ∧ eval 1 (C j)=d j) ∧
      (∀ i, (V i).natDegree ≤ l-b ∧ eval 1 (V i)=a i) ∧
      ∀ i, z^(l+1) ∣ pull (H i) (fun j => (C j:Series)) - (V i:Series) := by
  obtain ⟨Z,hZ⟩ := extract hb _ _ hf
  have hC : ∀ j k, l-b ≤ k → k ≤ l → cf k (Z j)=d j := by
    intro j k hk hl
    have ht := hZ (.inr j) k hk hl
    simpa [swing,pull,Pi.single_apply,ite_mul,cf] using ht
  have hV : ∀ i k, l-b ≤ k → k ≤ l → cf k (pull (H i) Z)=a i :=
    fun i k hk hl => hZ (.inl i) k hk hl
  refine ⟨fun j => edge (l+1) (Z j),fun i => edge (l+1) (pull (H i) Z),?_,?_,
    fun i => reverse_mod _ _ _⟩
  · intro j
    exact ⟨edge_cap (b:=d j) (fun i h₁ h₂ => hC j i h₁ (by omega)),
      (edge_one _ l).trans (hC j l (by omega) le_rfl)⟩
  · intro i
    exact ⟨edge_cap (b:=a i) (fun k h₁ h₂ => hV i k h₁ (by omega)),
      (edge_one _ l).trans (hV i l (by omega) le_rfl)⟩

def quiet (H : I → J → Series) (l b : ℕ) (x : (I ⊕ J) × Fin (b+1) → ℚ) :=
  ∀ (j : J) (t : Fin (l+1)), ∑ i, cf t.val (factor (swing H) b i j) * x i = 0

def signal (a : I → ℚ) (d : J → ℚ) {b : ℕ} (x : (I ⊕ J) × Fin (b+1) → ℚ) :=
  ∑ i, (Sum.elim a (-d)) i.1 * x i

theorem ev_nonzero {l b : ℕ} (hb : b ≤ l) (H : I → J → Series)
    (a : I → ℚ) (d : J → ℚ) (i : I) (j : J) (hne : a i ≠ 0 ∨ d j ≠ 0)
    (hgap : ∀ (C : J → Poly) (V : I → Poly),
      (∀ k, (C k).natDegree ≤ l-b) → (∀ k, (V k).natDegree ≤ l-b) →
      (∀ k, z^(l+1) ∣ pull (H k) (fun t => (C t:Series)) - (V k:Series)) →
      C j=0 ∧ ∀ t, H i t ≠ 0 → C t=0) :
    ∃ x : (I ⊕ J) × Fin (b+1) → ℚ, quiet H l b x ∧ signal a d x ≠ 0 := by
  by_contra! he
  obtain ⟨C,V,hC,hV,hq⟩ := backward_image hb H a d he
  obtain ⟨hj,hi⟩ := hgap C V (fun k => (hC k).1) (fun k => (hV k).1) hq
  rcases hne with ha|hd
  · have hp : pull (H i) (fun t => (C t:Series))=0 := by
      apply sum_eq_zero
      intro t _
      by_cases h : H i t=0
      · simp [h]
      · simp [hi t h]
    have hz := hq i
    rw [hp,zero_sub,dvd_neg,PowerSeries.X_pow_dvd_iff] at hz
    have hv : V i=0 := by
      by_contra hn
      have heq := hz (V i).natDegree (by have := (hV i).1;omega)
      rw [coeff_coe,coeff_natDegree] at heq
      exact leadingCoeff_ne_zero.mpr hn heq
    exact ha (by rw [←(hV i).2,hv,eval_zero])
  · exact hd (by rw [←(hC j).2,hj,eval_zero])
end
#print axioms backward_image
#print axioms ev_nonzero
end E68.Torus
