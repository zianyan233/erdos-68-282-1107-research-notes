import DeepPole
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! 倒数远对加入前后的 Lagrange 权范数。 -/
namespace Erdos1107.DeepPole
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem nonvanish {s : K} (h : 0 < ‖s‖) : s ≠ 0 := norm_ne_zero_iff.mp h.ne'

theorem local_factor {s x : K} (hs : ‖s‖ < 1) (hx : ‖x‖ ≤ 1) :
    ‖1-s*x‖ = 1 := by
  apply unit_sub (norm_one)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hs

/-- F₀(1/s) 的范数不受有限节点选取影响。 -/
theorem far_product {s : K} (hs : ‖s‖ < 1) (hs0 : 0 < ‖s‖)
    (xs : List K) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1) :
    ‖(xs.map (fun x => 1/s-x)).prod‖ = 1 / ‖s‖^xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hx a (by simp)
    have h := ih fun x h => hx x (by simp [h])
    have hne := nonvanish hs0
    have h1 : 1/s-a = (1-s*a)/s := by field_simp
    rw [List.map_cons, List.prod_cons, norm_mul, h, h1, norm_div, local_factor hs ha,
      List.length_cons, pow_succ, div_mul_div_comm, one_mul, mul_comm ‖s‖]

/-- 两个新增权都由同一公式得到；J 为所需范数的倒数。 -/
theorem far_weight {s t A B : K} {J : ℝ}
    (hs : ‖s‖ < 1) (hs0 : 0 < ‖s‖)
    (xs : List K) (hx : ∀ x ∈ xs, ‖x‖ ≤ 1)
    (hgap : ‖t-s‖ = ‖s‖^(xs.length+1) * J) (hnum : ‖A-t*B‖ = 1) :
    ‖(A-t*B) / ((xs.map (fun x => 1/s-x)).prod * (1-t/s))‖ = 1 / J := by
  have hs' := nonvanish hs0
  have h : 1-t/s = (s-t)/s := by field_simp
  rw [norm_div, hnum, norm_mul, far_product hs hs0 xs hx, h, norm_div,
    norm_sub_rev s t, hgap, pow_succ]
  have hd : 1 / ‖s‖^xs.length * (‖s‖^xs.length * ‖s‖ * J / ‖s‖) = J := by
    have hne := hs0.ne'
    field_simp
  rw [hd]

/-- 旧节点 x：N=μ(Gₓ)，L=μ(zGₓ)，T=μ(z²Gₓ)，D=F₀'(x)。 -/
theorem old_weight {s t x N L T D : K}
    (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) (hx : ‖x‖ ≤ 1)
    (hn : ‖N‖ = 1) (hl : ‖L‖ ≤ 1) (hu : ‖s*t*T‖ < 1) :
    ‖(N - (s+t)*L + s*t*T) / (D * (1-s*x) * (1-t*x))‖ = 1 / ‖D‖ := by
  have h : ‖(s+t)*L‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans_lt
      ((norm_add_le_max s t).trans_lt (max_lt hs ht))
  rw [norm_div, unit_add (unit_sub hn h) hu, norm_mul, norm_mul, local_factor hs hx,
      local_factor ht hx, mul_one, mul_one]

#print axioms local_factor
#print axioms far_product
#print axioms far_weight
#print axioms old_weight
end Erdos1107.DeepPole
