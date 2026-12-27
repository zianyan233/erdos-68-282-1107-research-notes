import NewNode
namespace E68.Newton
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 720000

def w (D : ℕ) (P : ℤ[X]) (j : ℕ) : ℝ :=
  |value P j| / a j ^ D / gap j
def cost (D : ℕ) (P : ℤ[X]) : ℝ := ∑' j, w D P j

theorem w_pos (D : ℕ) (P : ℤ[X]) (j : ℕ) : 0 ≤ w D P j := by
  unfold w
  have ha := a_pos j
  have hg := gap_pos j
  positivity

theorem w_sum {D : ℕ} {P : ℤ[X]} (hp : P.natDegree ≤ D) : Summable (w D P) := by
  let b : ℝ := ∑ k ∈ range (D+1), |((P.coeff k:ℤ):ℝ)|
  have hs : Summable (fun j => 1 / gap j) := E68.Hyper.originalSummable.congr
    (by intro j; simp [gap,a,node])
  apply (hs.mul_left b).of_nonneg_of_le (w_pos _ _)
  intro j
  have hg := gap_pos j
  have ha := a_pos j
  rw [w, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ hg.le
  rw [div_le_iff₀ (by positivity)]
  have he : value P j = ∑ k ∈ range (D+1), ((P.coeff k:ℤ):ℝ)*a j ^ k := by
    unfold value a
    rw [eval_eq_sum_range' (by omega : P.natDegree < D+1)]
    push_cast
    rfl
  rw [he]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  unfold b
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [abs_mul,abs_pow,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [a_base j]) (by have := mem_range.mp hk; omega))
    (abs_nonneg _)

theorem w_mul (D : ℕ) (P Q : ℤ[X]) (j : ℕ) :
    w D (P*Q) j = w D P j * |value Q j| := by
  unfold w value
  rw [eval_mul, Int.cast_mul,abs_mul]
  ring

theorem w_basis {s j D : ℕ} (hs : s ≤ D) (hj : s ≤ j) :
    w D (basis s) j = normed s j / (a j ^ (D-s) * gap j) := by
  unfold w normed
  have ha := a_pos j
  have hg := gap_pos j
  rw [abs_of_pos (basis_pos hj),show a j ^ D = a j ^ s * a j ^ (D-s) by
    rw [← pow_add, Nat.add_sub_of_le hs]]
  field_simp

theorem w_main {s j D : ℕ} (hs : s ≤ D) (hj : s ≤ j) :
    0 < w D (basis s) j ∧
      w D (basis s) j ≤ 1 / (a j ^ (D-s) * gap j) := by
  have ha := a_pos j
  have hg := gap_pos j
  obtain ⟨hl,hu⟩ := normed_bounds hj
  rw [w_basis hs hj]
  exact ⟨div_pos (by linarith) (by positivity),div_le_div_of_nonneg_right hu (by positivity)⟩

theorem gap_growth (s t : ℕ) : 4^t * gap s ≤ gap (s+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) (gap_step _)

theorem w_prev {s j : ℕ} (hj : j < s) (D : ℕ) : w D (basis s) j = 0 := by
  simp [w,value,basis_root hj]

theorem cost_basis {s D : ℕ} (hs : s ≤ D) :
    0 < cost D (basis s) ∧ cost D (basis s) < 2*w D (basis s) s := by
  have hu := w_sum (P:=basis s) (D:=D) (by rw [basis_deg]; exact hs)
  have hw := (w_main hs (le_refl s)).1
  have hpos := hu.tsum_pos (w_pos D (basis s)) s hw
  unfold cost
  refine ⟨hpos,?_⟩
  have hg := gap_pos s
  have ha := a_pos s
  let C := 1 / (a s ^ (D-s) * gap s)
  have hc : 0 < C := by unfold C; positivity
  have hx : C ≤ 2*w D (basis s) s := by
    unfold C
    rw [w_basis hs le_rfl,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [(normed_bounds (le_refl s)).1])
      (by positivity)
  have he := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left
    (C/4)
  have hb : ∀ t, w D (basis s) (t+(s+1)) ≤ C/4*(1/4:ℝ)^t := by
    intro t
    have ht := (w_main hs (by omega : s ≤ t+(s+1))).2
    refine ht.trans ?_
    have ht1 := a_mono.monotone (show s ≤ t+(s+1) by omega)
    have ht2 := gap_growth s (t+1)
    rw [show s+(t+1)=t+(s+1) by omega] at ht2
    have hr : a s ^ (D-s) * (4^(t+1)*gap s) ≤ a (t+(s+1))^(D-s)*gap (t+(s+1)) :=
      mul_le_mul (pow_le_pow_left₀ ha.le ht1 _) ht2 (by positivity)
        (by have := a_pos (t+(s+1)); positivity)
    refine (one_div_le_one_div_of_le (by positivity) hr).trans_eq ?_
    unfold C
    rw [div_pow,one_pow,pow_succ]
    field_simp
  rw [← hu.sum_add_tsum_nat_add (s+1),sum_range_succ,
    sum_eq_zero (fun j hj => w_prev (mem_range.mp hj) D), zero_add]
  have ht := (summable_nat_add_iff (s+1)).mpr hu
  have hf := ht.tsum_le_tsum hb he.summable
  rw [he.tsum_eq] at hf
  norm_num at hf
  linarith

end
#print axioms w_sum
#print axioms cost_basis
end E68.Newton
