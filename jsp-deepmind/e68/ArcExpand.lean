import ArcStep
namespace E68.Arc
noncomputable section
set_option maxHeartbeats 1800000

theorem zeros (l : List ℕ) (x : ℕ) : step l (fun _ => 0) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons h l ih => simp [step,dif,ih]

theorem expand (l : List ℕ) (x h P b : ℕ) (ts us : List ℕ) (L U : ℝ)
    (hp : 0 < P)
    (ht : ∀ t ∈ ts, P ≤ t ∧ t ≤ b)
    (hu : ∀ t ∈ us, P ≤ t ∧ t ≤ b+h)
    (hk : ∀ w : List ℕ, w.length = ts.length + us.length + 1 →
      (∀ t ∈ w, P ≤ t ∧ t ≤ b+h) →
      L ≤ step l (kern w) x ∧ step l (kern w) x ≤ U) :
    h * (ts.length:ℝ) * L ≤ step l (fun y => dif h (kern ts) y * kern us y) x ∧
    step l (fun y => dif h (kern ts) y * kern us y) x ≤ h * (ts.length:ℝ) * U := by
  induction ts generalizing us with
  | nil => simp [kern,dif,zeros]
  | cons a ts ih =>
    have ha := ht a (by simp)
    have ht' (t : ℕ) (hm : t ∈ ts) := ht t (by simp [hm])
    have hu' : ∀ t ∈ (a+h)::us, P ≤ t ∧ t ≤ b+h := by
      intro t hm
      rcases List.mem_cons.mp hm with h1|h1
      · omega
      · exact hu t h1
    have h1 := hk (a::(a+h)::(ts++us)) (by simp;omega) (by
      intro t hm
      simp only [List.mem_cons,List.mem_append] at hm
      rcases hm with e|e|e|e
      · omega
      · omega
      · have := ht' t e;omega
      · exact hu t e)
    have h2 := ih ((a+h)::us) ht' hu' (by
      intro w hw hh
      apply hk _ _ hh
      simp only [List.length_cons] at *
      omega)
    have he : (fun y => dif h (kern (a::ts)) y * kern us y) =
        fun y => (h:ℝ) * kern (a::(a+h)::(ts++us)) y +
        dif h (kern ts) y * kern ((a+h)::us) y := by
      funext y
      exact split _ _ _ _ _ (by omega)
    rw [he,plus,scale,List.length_cons]
    push_cast
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg (α:=ℝ) h),h2.1]
    · nlinarith only [mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg (α:=ℝ) h),h2.2]

#print axioms expand
end
end E68.Arc
