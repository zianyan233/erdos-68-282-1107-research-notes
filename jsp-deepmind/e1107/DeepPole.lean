import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

/-! 第二个极点突深时，由一对倒数节点精确消去误差。
  先在闭单位球上作压缩；用统一的非阿基米德范数，包含奇素数处。 -/
namespace Erdos1107.DeepPole
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem unit_add {a b : K} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  have h : ‖b‖ < ‖a‖ := by rwa [ha]
  rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, ha]

theorem unit_sub {a b : K} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a - b‖ = 1 := by
  rw [sub_eq_add_neg]
  exact unit_add ha (by rwa [norm_neg])

theorem ball_sq_diff {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a^2 - b^2‖ ≤ 1 := by
  have h (x : K) (hx : ‖x‖ ≤ 1) : ‖x^2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le (h a ha) (by rw [norm_neg]; exact h b hb))

variable [CompleteSpace K]

/-- 归一到常数项和线性项都是单位，二次项严格小。 -/
theorem normalized {A B C d : K}
    (h2 : ‖(2:K)‖ = 1) (ha : ‖A‖ = 1) (hb : ‖B‖ = 1)
    (hc : ‖C‖ < 1) (hd : ‖d‖ < 1) :
    ∃ x : K, ‖x‖ = 1 ∧ A + C * (x^2 - d^2) = x * (2*B) := by
  let f := fun x : K => (A + C * (x^2 - d^2)) / (2 * B)
  have hden : ‖2 * B‖ = 1 := by rw [norm_mul, h2, hb, one_mul]
  have hde : 2 * B ≠ 0 := norm_ne_zero_iff.mp (hden.trans_ne one_ne_zero)
  have hf (x : K) (hx : ‖x‖ ≤ 1) : ‖f x‖ = 1 := by
    have ht : ‖C * (x^2 - d^2)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ball_sq_diff hx hd.le)).trans_lt hc
    dsimp only [f]
    rw [norm_div, hden, div_one, unit_add ha ht]
  let S := Metric.closedBall (0:K) 1
  have hS (x : K) : x ∈ S ↔ ‖x‖ ≤ 1 := by simp [S, Metric.mem_closedBall]
  have hmap : Set.MapsTo f S S := fun x hx => (hS _).mpr (hf _ ((hS x).mp hx)).le
  let k : NNReal := ⟨‖C‖, norm_nonneg _⟩
  have hcontr : ContractingWith k (hmap.restrict f S S) := by
    refine ⟨show ‖C‖ < 1 from hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ ‖C‖ * dist x.val y.val
    have hadd : ‖x.val + y.val‖ ≤ 1 := (norm_add_le_max _ _).trans
      (max_le ((hS _).mp x.property) ((hS _).mp y.property))
    rw [dist_eq_norm, dist_eq_norm, show f x.val - f y.val =
        C * (x.val - y.val) * (x.val + y.val) / (2 * B) from by
          dsimp only [f]; rw [← sub_div]; congr 1; ring]
    rw [norm_div, hden, div_one, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hadd
  have hz : (0:K) ∈ S := (hS _).mpr (by simp)
  obtain ⟨x,hx,heq,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmap hcontr hz (edist_ne_top _ _)
  refine ⟨x, heq.eq ▸ hf x ((hS x).mp hx), (div_eq_iff hde).mp heq.eq⟩

/-- B 为深矩，ρ 是其倒重量，d 是远对的相对半间距。
    合成总矩为零，且两项去因子矩都仍是单位。 -/
theorem inverse_pair {A B C ρ d : K}
    (h2 : ‖(2:K)‖ = 1) (ha : ‖A‖ = 1) (hb : ‖B * ρ‖ = 1)
    (hc : ‖C * ρ^2‖ < 1) (hd : ‖d‖ < 1) :
    ∃ s t : K, ‖s‖ = ‖ρ‖ ∧ ‖t‖ = ‖ρ‖ ∧ ‖t-s‖ = ‖ρ‖ * ‖d‖ ∧
      A - (s+t)*B + s*t*C = 0 ∧ ‖A-s*B‖ = 1 ∧ ‖A-t*B‖ = 1 := by
  obtain ⟨x,hx,he⟩ := normalized h2 ha hb hc hd
  let s := ρ * (x-d)
  let t := ρ * (x+d)
  have hsu := unit_sub hx hd
  have htu := unit_add hx hd
  have hs : ‖s‖ = ‖ρ‖ := by dsimp only [s]; rw [norm_mul, hsu, mul_one]
  have ht : ‖t‖ = ‖ρ‖ := by dsimp only [t]; rw [norm_mul, htu, mul_one]
  have hst : ‖t-s‖ = ‖ρ‖ * ‖d‖ := by
    rw [show t-s = 2*ρ*d from by dsimp only [s,t]; ring, norm_mul, norm_mul, h2, one_mul]
  have he' : A - (s+t)*B + s*t*C = 0 := by
    rw [show A - (s+t)*B + s*t*C = A + C * ρ^2 * (x^2 - d^2) - x * (2*(B*ρ)) from by
      dsimp only [s,t]; ring, he, sub_self]
  have hsmall : ‖s*t*C‖ < 1 := by
    rw [norm_mul, norm_mul, hs, ht, mul_comm, ← sq, ← norm_pow, ← norm_mul]
    exact hc
  have heA : A = (s+t)*B - s*t*C := by
    exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left he') |>.trans (by ring)
  refine ⟨s,t,hs,ht,hst,he',?_,?_⟩
  · rw [heA, show (s+t)*B - s*t*C - s*B = B*ρ*(x+d) - s*t*C from by dsimp only [t]; ring]
    exact unit_sub (by rw [norm_mul, hb, htu, one_mul]) hsmall
  · rw [heA, show (s+t)*B - s*t*C - t*B = B*ρ*(x-d) - s*t*C from by dsimp only [s]; ring]
    exact unit_sub (by rw [norm_mul, hb, hsu, one_mul]) hsmall

#print axioms unit_add
#print axioms unit_sub
#print axioms ball_sq_diff
#print axioms normalized
#print axioms inverse_pair
end Erdos1107.DeepPole
