import FrontStable

namespace E68.Front
open E68.Differences E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 2800

/-- 三个真矩形尾上不可能有两条短的独立近齐次关系。 -/
theorem corners {h : ℕ} (hh : 0 < h) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ t g : ℕ, 300*h^2 ≤ t → 1000 ≤ t → 4*t ≤ s → 300*h*g ≤ t →
      ∀ X : ℝ, 0 ≤ X →
      point X (s-h) (t+g) ≤ H s t → 1 ≤ point X s t → point X s t ≤ H s t →
      point X (s+h) (t-g) ≤ H s t →
      let x := corner X (s-h) (t+g)
      let y := corner X s t
      let z := corner X (s+h) (t-g)
      ∀ a b c d e f : ℤ, tight s t x y z a b c → tight s t x y z d e f →
        proportional a b c d e f := by
  obtain ⟨n,hn⟩ := triple hh
  refine ⟨max (max 262144 (2*h)) n,?_⟩
  intro s hs t g ht ht1 hst hg X hX hx hy hyy hz x y z a b c d e f hA hF
  have hs8 : 8 ≤ s := by omega
  have hs0 : 262144 ≤ s := by omega
  have hg1 : 300*g ≤ t := by nlinarith [Nat.mul_le_mul_right g hh]
  have h1 := near hs0 ht1 hst (by omega : s ≤ 2*(s-h)) (by omega : 9*t ≤ 10*(t+g)) hX hx
  have h2 := near hs0 ht1 hst (by omega : s ≤ 2*s) (by omega : 9*t ≤ 10*t) hX hyy
  have h3 := near hs0 ht1 hst (by omega : s ≤ 2*(s+h)) (by omega : 9*t ≤ 10*(t-g)) hX hz
  have hz' : |point X (s+h) (t-g)| ≤ H s t := by
    rw [abs_of_nonneg (by unfold point;positivity)];exact hz
  exact hn s (by omega) t g ht ht1 hg X hy hyy hz' a b c d e f
    (stable hs8 h1 h2 h3 hA) (stable hs8 h1 h2 h3 hF)

/-- 每个矩形的补集，整列截至 n-1，加其余列的前 t-1 层。 -/
def lowerLeft (X : ℝ) (n t : ℕ) :=
  X * ((∑ i ∈ range (n-2), 1 / (((i+2).factorial:ℝ)-1)) +
    ∑ j ∈ range (t-1), layer (j+1) (n-1))

theorem split_original (X : ℝ) {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    X * (∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1)) - lowerLeft X n t = corner X n t := by
  let f := fun i : ℕ => 1 / (((i+2).factorial:ℝ)-1)
  have hs : HasSum f (∑' i, f i) := originalSummable.hasSum
  have he : resid (n-1) 0 = (∑' i, f i) - ∑ i ∈ range (n-2), f i := by
    rw [res_init]
    apply HasSum.tsum_eq
    apply ((hasSum_nat_add_iff' (n-2)).mpr hs).congr_fun
    intro i
    unfold f
    rw [show i+(n-2)+2=n-1+(i+1) by omega]
  rw [res_split (by omega : 1 ≤ n-1) (t-1)] at he
  unfold f at he
  rw [lowerLeft,corner]
  linear_combination -X * he

end
#print axioms corners
#print axioms split_original
end E68.Front
