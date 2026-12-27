import BinProject
import DiffLayers

namespace E68.Bins
open E68.Hyper E68.Differences Finset
noncomputable section
set_option maxHeartbeats 1200000

def group (m X t : ℕ) := (grid (X^t)).filter
  (fun p => m < p.1 ∧ X^(t-1) < p.1.factorial^p.2)

def loads (m X D t : ℕ) := ∑ p ∈ group m X t, D^t / p.1.factorial^p.2

def Paid (m X D L : ℕ) := ∀ t ≤ L, ∀ p ∈ group m X t, p.1.factorial^p.2 ∣ D^t

theorem load {m X D L : ℕ} (hD : 1 ≤ D) (hp : Paid m X D L) (t : ℕ) (ht : t ≤ L) :
    bins D (loads m X D) t = ∑ p ∈ group m X t, (atom p:ℝ) := by
  unfold bins loads
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro p h
  have h0 : (↑(p.1.factorial^p.2:ℕ):ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div (hp t ht p h) h0]
  simp [atom]
  field_simp

theorem level {m X : ℕ} (hX : 1 ≤ X) (L : ℕ) :
    ∑ t ∈ range (L+1), ∑ p ∈ group m X t, (atom p:ℝ) =
    ∑ p ∈ (grid (X^L)).filter (fun p => m < p.1), (atom p:ℝ) := by
  induction L with
  | zero =>
    have hg : grid 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨n,k⟩ h
      obtain ⟨hn,hk,hu⟩ := mem_grid.mp h
      have hl := (Nat.self_le_factorial n).trans
        (show n.factorial ≤ n.factorial^k by
          simpa only [pow_one] using Nat.pow_le_pow_right n.factorial_pos hk)
      omega
    simp [group,hg]
  | succ L ih =>
    let f := (grid (X^(L+1))).filter (fun p => m < p.1)
    let w (p : ℕ × ℕ) := p.1.factorial^p.2 ≤ X^L
    have he : f.filter w = (grid (X^L)).filter (fun p => m < p.1) := by
      ext ⟨n,k⟩
      simp only [f,w,mem_filter,mem_grid]
      have hu : X^L ≤ X^(L+1) := Nat.pow_le_pow_right hX (by omega)
      omega
    have he' : f.filter (fun p => ¬ w p) = group m X (L+1) := by
      ext ⟨n,k⟩
      simp [f,w,group,and_assoc]
    rw [sum_range_succ,ih,← he,← he']
    exact sum_filter_add_sum_filter_not f w _

def SmallBox {T : ℕ} (D L : ℕ) (b : ℕ → ℕ) (U : Fin (T+1) → ℕ) (θ : Fin T → ℕ)
    (a : Fin (T+1) → ℤ) (h : ℕ) : Prop :=
  First (lift D a) h ∧ (∀ j, |a j| ≤ U j) ∧ ∀ i : Fin T,
    |(D:ℝ)^(i.val+1)*conv (lift D a) (bins D b) L (T+(i.val+1))| < (θ i:ℝ)

theorem construct {T D L : ℕ} (hD : 1 ≤ D) (hL : 2*T ≤ L)
    (b : ℕ → ℕ) (U : Fin (T+1) → ℕ) (θ : Fin T → ℕ) (hp : ∀ i, 0 < θ i)
    (hs : ∏ i, (cap U (panel T b i) / θ i + 1) < ∏ j, (U j + 1)) :
    ∃ a h, SmallBox D L b U θ a h := by
  obtain ⟨a,⟨j,hj⟩,hu,hb⟩ := block U b θ hp hs
  have he : ∃ i, lift D a i ≠ 0 := by
    exact ⟨j,mul_ne_zero hj (pow_ne_zero _ (by positivity))⟩
  obtain ⟨h,hf⟩ := first he
  refine ⟨a,h,hf,hu,?_⟩
  intro i
  rw [high hD a b i hL]
  exact_mod_cast hb i

/-- 以原题 S 为左端。非零的是整数乘子，不是有符号实误差。 -/
theorem original {T D L m : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hL : 2*T ≤ L)
    (b : ℕ → ℕ) (U : Fin (T+1) → ℕ) (θ : Fin T → ℕ) (hp : ∀ i, 0 < θ i)
    (hs : ∏ i, (cap U (panel T b i) / θ i + 1) < ∏ j, (U j + 1)) :
    ∃ a h, SmallBox D L b U θ a h ∧ (↑(W m):ℤ)*moment (lift D a) h ≠ 0 ∧
    ∃ z : ℤ, (↑((↑(W m):ℤ)*moment (lift D a) h):ℝ)*
      (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) - z =
      (W m:ℝ)*err D L a b h (resid m 0) := by
  obtain ⟨a,h,hb⟩ := construct hD hL b U θ hp hs
  obtain ⟨u,hu⟩ := clear_initial hm 1
  rw [one_mul] at hu
  have hw : (↑(W m):ℤ) ≠ 0 := by exact_mod_cast (Wpos m).ne'
  refine ⟨a,h,hb,mul_ne_zero hw hb.1.2.1,
    u*moment (lift D a) h+(W m:ℤ)*lowSum D a b h,?_⟩
  have he := affine hD (by omega : T ≤ L) b hb.1 (resid m 0)
  unfold S at hu
  push_cast
  linarith only [congrArg (fun x : ℝ => (moment (lift D a) h:ℝ)*x) hu,
    congrArg (fun x : ℝ => (W m:ℝ)*x) he]

end
#print axioms load
#print axioms level
#print axioms construct
#print axioms original
end E68.Bins
