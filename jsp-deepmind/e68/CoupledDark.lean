import CoupledBound
namespace E68.Coupled
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {S : Sys ι} {v : ι → ℚ} {Q R : Row ι} {n : ℕ}

def test (v : ι → ℚ) (Q : Row ι) := ∑ i, (Q i).eval 1 * v i

def dark (S : Sys ι) (v : ι → ℚ) (Q : Row ι) (n : ℕ) :=
  ∀ j < n, test v (tower S Q j) = 0

theorem test_add (v : ι → ℚ) (Q R : Row ι) :
    test v (Q+R) = test v Q + test v R := by
  simp only [test,Pi.add_apply,eval_add,add_mul,sum_add_distrib]

theorem test_scale (v : ι → ℚ) (Q : Row ι) (f : Poly) :
    test v (f • Q) = f.eval 1 * test v Q := by
  simp only [test,Pi.smul_apply,smul_eq_mul,eval_mul,mul_sum,mul_assoc]

theorem flow_add (S : Sys ι) (Q R : Row ι) :
    flow S (Q+R) = flow S Q + flow S R := by
  funext i
  simp only [flow,Pi.add_apply,map_add,add_mul,sum_add_distrib,mul_add]
  ring

theorem tower_at (S : Sys ι) (Q : Row ι) (m n : ℕ) :
    tower S (tower S Q m) n = tower S Q (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,ih,←tower];rfl

theorem dark_more :
    dark S v Q (n+1) ↔ test v Q = 0 ∧ dark S v (flow S Q) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    change test v (tower S (tower S Q 1) j) = 0
    rw [tower_at]; exact h _ (by omega)
  · rintro ⟨h1,h2⟩ j hj
    cases j with
    | zero => exact h1
    | succ j =>
      rw [ Nat.add_comm j 1,←tower_at]
      exact h2 j (by omega)

theorem dark.smaller (h : dark S v Q n) {m : ℕ} (hm : m ≤ n) : dark S v Q m :=
  fun i hi => h i (hi.trans_le hm)

theorem dark.add (h : dark S v Q n) (he : dark S v R n) : dark S v (Q+R) n := by
  induction n generalizing Q R with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [dark_more] at h he ⊢
    rw [test_add,flow_add,h.1,he.1,add_zero]
    exact ⟨rfl,ih h.2 he.2⟩

theorem dark.scale (h : dark S v Q n) (f : Poly) : dark S v (f • Q) n := by
  induction n generalizing Q f with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [dark_more,test_scale,flow_scale,(dark_more.mp h).1,mul_zero]
    exact ⟨rfl,(ih (h.smaller (by omega)) _).add (ih (dark_more.mp h).2 _)⟩

theorem dark.sigma {α : Type} {f : α → Row ι}
    (s : Finset α) (h : ∀ i, dark S v (f i) n) :
    dark S v (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    have h0 : ∀ j, tower S (0:Row ι) j = 0 := by
      intro j;induction j with
      | zero => rfl
      | succ j ih => rw [tower,ih];funext i;simp [flow]
    intro i _
    rw [h0];simp [test]
  | insert i s hi ih =>
    rw [sum_insert hi];exact (h i).add ih

#print axioms dark_more
#print axioms dark.scale
#print axioms dark.sigma
end
end E68.Coupled
