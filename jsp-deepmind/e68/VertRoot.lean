import VertBins
namespace E68.Vert
open Finset PowerSeries E68.Differences
noncomputable section
set_option maxHeartbeats 1300000
variable {N b m : ℕ} {U p q : ℤ} {B c : Row}
def eval (b : ℕ) (B : Row) (r : ℝ) : ℝ := ∑ i ∈ range (b+1), re B i * r^i

theorem project (hB : B b = 0) (hr : Factor b U c B p q) (r : ℝ) :
    (q:ℝ)*(eval b c r+U*eval b B r) + p*r*eval b B r = 0 := by
  have hr' : r*eval b B r = eval b (raise B) r := by
    unfold eval
    rw [sum_range_succ' (f:=fun i => re (raise B) i * r^i),sum_range_succ]
    simp only [re,raise,hB,Int.cast_zero,zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [mul_assoc (p:ℝ),hr']
  simp only [eval,mul_sum,←sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have hh := congrArg (fun n : ℤ => (n:ℝ)) (hr i (by have := mem_range.mp hi;omega))
  simp only [J,Int.cast_add,Int.cast_mul,Int.cast_zero] at hh
  unfold re
  linarith only [congrArg (fun t : ℝ => t*r^i) hh]

theorem onRoot {Q D : ℕ} (hq : 0 < Q) (hB : B b = 0)
    {r y : ℝ} (hr : 0 < r) (he : (q:ℝ) = Q*r)
    (h : Q * (r * ht b (V U c B y) + |r*(D-y)-U| * ht b (re B)) < 1) :
    Factor b U c B (q*D-Q*U) q ∧ (D:ℝ)*r*eval b B r+eval b c r = 0 := by
  have hx : 0 < (q:ℝ) := by rw [he];positivity
  have ha : Factor b U c B (q*D-Q*U) q := by
    apply rational (y:=y)
    rw [abs_of_pos hx]
    have hh : (↑(q*D-Q*U:ℤ):ℝ)-q*y = Q*(r*(D-y)-U) := by
      push_cast;rw [he];ring
    rw [hh,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),he]
    linarith only [h]
  refine ⟨ha,?_⟩
  have hp := project hB ha r
  push_cast at hp
  apply mul_left_cancel₀ hx.ne'
  rw [mul_zero]
  rw [he] at hp ⊢
  linarith only [hp]

theorem Qres {a : ℤ} {l : ℕ} (hm : 1 ≤ m)
    (hs : (l:ℝ)*(∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) = a) :
    ∃ q : ℤ, (q:ℝ) = (l*W m:ℕ)*resid m 0 := by
  obtain ⟨u,hu⟩ := clear_initial hm l
  refine ⟨(W m:ℤ)*a-u,?_⟩
  unfold E68.Hyper.S at hu
  push_cast at hu ⊢
  rw [←hs]
  linarith only [hu]

#print axioms project
#print axioms onRoot
#print axioms Qres
end
end E68.Vert
