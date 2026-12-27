import TopProduct
/-! BC：各叉积的次数若低于主向量次数，则本原首层强制整多项式比例。 -/
noncomputable section
namespace Erdos1107.Top
open MvPolynomial Finset
variable {σ K I : Type*} [Field K] [Fintype I]
local notation "P" => MvPolynomial σ K
local notation "H" => MvPolynomial.homogeneousComponent

theorem peel (A J : I → P) {D m : ℕ} (hd : 0 < D)
    (ha : ∀ i, (A i).totalDegree ≤ D) (hj : ∀ i, (J i).totalDegree ≤ m)
    (hp : primitive (fun i => H D (A i)))
    (hx : ∀ i j, (A i * J j - A j * J i).totalDegree < D) :
    ∃ c : P, ∀ i, H m (J i) = H D (A i) * c ∧
      (0<m → (J i - A i*c).totalDegree < m) := by
  have h (i j : I) :
      H D (A i)*H m (J j) = H D (A j)*H m (J i) := by
    rw [← top_mul _ _ (ha i) (hj j),← top_mul _ _ (ha j) (hj i)]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact homogeneousComponent_eq_zero _ _ ((hx i j).trans_le (Nat.le_add_right _ _))
  obtain ⟨c,hc⟩ := ratio _ _ hp h
  have hdeg : c ≠ 0 → D + c.totalDegree = m := by
    intro hz
    have hn : ∃ i, H D (A i) ≠ 0 := by
      by_contra! hh
      exact not_isUnit_zero (hp 0 fun i => by simp [hh])
    obtain ⟨i,hi⟩ := hn
    have ne : H m (J i) ≠ 0 := by rw [hc]; exact mul_ne_zero hi hz
    have e := (homogeneousComponent_isHomogeneous m (J i)).totalDegree ne
    rw [hc,totalDegree_mul_of_isDomain hi hz,
      (homogeneousComponent_isHomogeneous D (A i)).totalDegree hi] at e
    exact e
  refine ⟨c,fun i => ⟨hc i,fun hm => ?_⟩⟩
  have e : J i-A i*c = (J i-H m (J i))-(A i-H D (A i))*c := by rw [hc]; ring
  rw [e]
  refine lt_of_le_of_lt (totalDegree_sub _ _) (max_lt (drop _ (hj i) hm) ?_)
  by_cases hc0 : c = 0
  · simpa [hc0] using hm
  · exact lt_of_le_of_lt (totalDegree_mul _ _)
      ((Nat.add_lt_add_right (drop _ (ha i) hd) _).trans_eq (hdeg hc0))

theorem descent (A : I → P) {D : ℕ} (hd : 0 < D)
    (ha : ∀ i, (A i).totalDegree ≤ D)
    (hp : primitive (fun i => H D (A i))) (J : I → P)
    (hx : ∀ i j, (A i * J j - A j * J i).totalDegree < D) :
    ∃ c : P, ∀ i, J i = A i * c := by
  suffices ∀ m : ℕ, ∀ U : I → P, (∀ i, (U i).totalDegree ≤ m) →
      (∀ i j, (A i * U j - A j * U i).totalDegree < D) →
      ∃ c : P, ∀ i, U i = A i * c from
    this (univ.sup fun i => (J i).totalDegree) J (fun i => Finset.le_sup
      (f:=fun i => (J i).totalDegree) (mem_univ i)) hx
  intro m
  induction m with
  | zero =>
    intro U hu he
    obtain ⟨c,hc⟩ := peel A U hd ha hu hp he
    have hc0 : c = 0 := by
      by_contra hn
      have hh (i : I) : H D (A i) = 0 := by
        by_contra hh
        have nn : H 0 (U i) ≠ 0 := by rw [(hc i).1]; exact mul_ne_zero hh hn
        have e := (homogeneousComponent_isHomogeneous 0 (U i)).totalDegree nn
        rw [(hc i).1,totalDegree_mul_of_isDomain hh hn,
          (homogeneousComponent_isHomogeneous D (A i)).totalDegree hh] at e
        omega
      exact not_isUnit_zero (hp 0 fun i => by simp [hh])
    refine ⟨0,fun i => ?_⟩
    rw [mul_zero,← homogeneousComponent_eq_self
      (totalDegree_zero_iff_isHomogeneous (p:=U i) |>.mp (Nat.eq_zero_of_le_zero (hu i))),
      (hc i).1,hc0,mul_zero]
  | succ m ih =>
    intro U hu he
    obtain ⟨c,hc⟩ := peel A U hd ha hu hp he
    obtain ⟨b,hb⟩ := ih (fun i => U i-A i*c)
      (fun i => Nat.le_of_lt_succ ((hc i).2 (Nat.succ_pos _)))
      (fun i j => by
        rw [show A i*(U j-A j*c)-A j*(U i-A i*c) = A i*U j-A j*U i by ring]
        exact he i j)
    refine ⟨b+c,fun i => ?_⟩
    rw [mul_add,← hb i,sub_add_cancel]

theorem cofactor_zero (A J v : I → P) {D : ℕ} (hd : 0 < D)
    (ha : ∀ i, (A i).totalDegree ≤ D) (hp : primitive (fun i => H D (A i)))
    (hx : ∀ i j, (A i * J j - A j * J i).totalDegree < D)
    (hz : ∑ i, J i * v i = 0) (hn : ∑ i, A i * v i ≠ 0) :
    ∀ i, J i = 0 := by
  obtain ⟨c,hc⟩ := descent A hd ha hp J hx
  have e : c * (∑ i, A i * v i) = 0 := by
    rw [mul_sum,← hz]
    exact sum_congr rfl fun i _ => by rw [hc]; ring
  intro i
  rw [hc,(mul_eq_zero.mp e).resolve_right hn,mul_zero]

#print axioms peel
#print axioms descent
#print axioms cofactor_zero
end Erdos1107.Top
