import FiberLimit
namespace E68.Fiber
open Filter
set_option maxHeartbeats 950000

/-- 任意足够大 D，存在一个连续切片，同一个切片对任意整系数 P,Q 生效。
    只需要 P 的常数项非零，甚至不要求 P 本身已支付。-/
theorem fiber_power : ∀ᶠ D : ℕ in atTop,
    ∃ n r : ℕ, 2 ≤ n ∧ 0 < r ∧
    ∀ P Q : Exp r → ℤ, P 0 ≠ 0 → paid n D Q → (D:ℝ) ≤ (cost n D P Q)^4 := by
  filter_upwards [missing,eventually_ge_atTop 1] with D hd hd0
  obtain ⟨n,r,hn,hr,hnd,hb⟩ := hd
  refine ⟨n,r,hn,hr,?_⟩
  intro P Q hp hQ
  have hc : (D:ℝ)/((n+r-1).factorial:ℝ)^r ≤ cost n D P Q :=
    not_lt.mp (fun hx => hnd (required hr hp hQ hx))
  have hp' : 0 < ((n+r-1).factorial:ℝ)^r := by positivity
  apply le_trans _ (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg D) hp'.le) hc 4)
  rw [div_pow, le_div_iff₀ (by positivity), pow_succ' (D:ℝ) 3]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)

#print axioms fiber_power
end E68.Fiber
