import TorusRanks
namespace E68.Torus
open E68.Transfer
noncomputable section
set_option maxHeartbeats 1200000

structure Pair where
  u : ℤ
  v : ℤ

def independent (a b : Pair) : Prop := a.u*b.v - b.u*a.v ≠ 0
def fits (a : Pair) (f H E : ℝ) : Prop :=
  |(a.u:ℝ)| ≤ H ∧ |(a.u:ℝ)*f - a.v| ≤ E

theorem one_line {x : ℤ} {y : ℕ} {a : Pair} {f H E B : ℝ} (ha : fits a f H E)
    (hxy : |(x:ℝ)-y*f| ≤ y*B) (hne : a.u*x-(y:ℤ)*a.v ≠ 0) :
    1 ≤ (y:ℝ)*(H*B+E) := by
  have he : (1:ℝ) ≤ |(a.u:ℝ)*x-(y:ℝ)*a.v| := by exact_mod_cast Int.one_le_abs hne
  refine he.trans ?_
  calc
    _ = |(a.u:ℝ)*(x-y*f)+y*(a.u*f-a.v)| := by congr 1;ring
    _ ≤ _ := abs_add_le _ _
    _ = |(a.u:ℝ)| * |x-y*f|+y*|a.u*f-a.v| := by
      rw [abs_mul,abs_mul]
      simp only [abs_of_nonneg (Nat.cast_nonneg y : (0:ℝ) ≤ y)]
    _ ≤ H*(y*B)+(y:ℝ)*E := add_le_add (mul_le_mul ha.1 hxy (abs_nonneg _)
      ((abs_nonneg _).trans ha.1)) (mul_le_mul_of_nonneg_left ha.2 (by positivity))
    _ = _ := by ring

theorem two_lines {x : ℤ} {y : ℕ} (hy : 0<y) {a b : Pair} {f H E B : ℝ}
    (hab : independent a b) (ha : fits a f H E) (hb : fits b f H E)
    (hxy : |(x:ℝ)-y*f| ≤ y*B) :
    1 ≤ (y:ℝ)*(H*B+E) := by
  by_cases h : a.u*x-(y:ℤ)*a.v = 0
  · apply one_line hb hxy
    intro h'
    apply hab
    apply mul_left_cancel₀ (show (y:ℤ)≠0 by positivity)
    rw [mul_zero]
    linear_combination b.u*h-a.u*h'
  · exact one_line ha hxy h

theorem separated {x : ℤ} {y : ℕ} (hy : 0<y) {a b : Pair} {f t H E B D : ℝ}
    (hab : independent a b) (ha : fits a f H E) (hb : fits b f H E)
    (hft : |t-f| ≤ D) (hbudget : (y:ℝ)*(H*(B+D)+E)<1) :
    B < |t-(x:ℝ)/y| := by
  by_contra! ht
  apply hbudget.not_ge
  apply two_lines (x:=x) hy hab ha hb
  have hyp : 0<(y:ℝ) := by positivity
  have he : (x:ℝ)-y*f=y*(x/y-f) := by field_simp
  rw [he,abs_mul,abs_of_pos hyp]
  apply mul_le_mul_of_nonneg_left _ hyp.le
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add ht hft)

theorem original_bound {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n K : ℕ} (hn : 2≤n) {a b : Pair} {H E : ℝ}
    (hab : independent a b) (ha : fits a (copyVal n K) H E) (hb : fits b (copyVal n K) H E) :
    1 ≤ ((q.den*stripped n:ℕ):ℝ) * (H*(4/(n.factorial:ℝ)^K)+E) := by
  obtain ⟨x,hx⟩ := forced_cut hq hn K
  dsimp only at hx
  apply two_lines (y:=q.den * stripped n) (x:=x) (Nat.mul_pos q.den_pos (Rat.den_pos _)) hab ha hb
  rw [abs_of_nonneg hx.1]
  exact hx.2

end
#print axioms two_lines
#print axioms separated
#print axioms original_bound
end E68.Torus
