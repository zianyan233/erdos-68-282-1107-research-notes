import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
/-! BC：多元最高齐次层的乘法与本原向量的比例。 -/
noncomputable section
namespace Erdos1107.Top
open MvPolynomial Finset

variable {σ K I : Type*} [Field K] [Fintype I]
local notation "P" => MvPolynomial σ K
local notation "H" => MvPolynomial.homogeneousComponent

theorem top_mul (f g : P) {m n : ℕ} (hf : f.totalDegree ≤ m) (hg : g.totalDegree ≤ n) :
    H (m+n) (f*g) = H m f * H n g := by
  classical
  ext d
  rw [coeff_homogeneousComponent]
  by_cases hd : d.degree = m+n
  · rw [ite_eq_left hd, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [coeff_homogeneousComponent,coeff_homogeneousComponent]
    have ha : x.1.degree + x.2.degree = m+n := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx, hd]
    by_cases h : x.1.degree = m
    · rw [ite_eq_left h,ite_eq_left (show x.2.degree = n by omega)]
    · rw [ite_eq_right h,zero_mul]
      rcases lt_or_ge m x.1.degree with e|e
      · rw [coeff_eq_zero_of_totalDegree_lt (hf.trans_lt e),zero_mul]
      · have h2 : n < x.2.degree := by omega
        rw [coeff_eq_zero_of_totalDegree_lt (hg.trans_lt h2),mul_zero]
  · rw [ite_eq_right hd]
    have h := homogeneousComponent_eq_self
      ((homogeneousComponent_isHomogeneous m f).mul (homogeneousComponent_isHomogeneous n g))
    conv_rhs => rw [← h]
    rw [coeff_homogeneousComponent,ite_eq_right hd]

theorem top_ne (f : P) (hf : f ≠ 0) :
    H f.totalDegree f ≠ 0 := by
  classical
  have hs : f.support.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using hf)
  obtain ⟨d,hd,he⟩ := exists_mem_eq_sup _ hs (fun d => d.degree)
  change f.totalDegree = d.degree at he
  intro h
  have e : (H f.totalDegree f).coeff d = (0 : P).coeff d := congrArg (fun z : P => z.coeff d) h
  rw [coeff_homogeneousComponent,ite_eq_left he.symm] at e
  simp only [AddMonoidAlgebra.coeff_zero] at e
  exact (mem_support_iff.mp hd) e

theorem drop (f : P) {m : ℕ} (hf : f.totalDegree ≤ m) (hm : 0<m) :
    (f-H m f).totalDegree < m := by
  have h₁ : (H m f).totalDegree ≤ m := by
    by_cases h : H m f = 0
    · simp [h]
    · exact ((homogeneousComponent_isHomogeneous m f).totalDegree h).le
  have h₂ := (totalDegree_sub f (H m f)).trans (max_le hf h₁)
  refine lt_of_le_of_ne h₂ fun h => ?_
  have e : f - H m f ≠ 0 := by
    intro hz
    rw [hz,totalDegree_zero] at h
    exact hm.ne h
  have hn := top_ne _ e
  rw [h,map_sub,homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous m f),
    sub_self] at hn
  exact hn rfl

def primitive (a : I → P) := ∀ z : P, (∀ i, z ∣ a i) → IsUnit z

theorem ratio (a b : I → P) (ha : primitive a)
    (he : ∀ i j, a i * b j = a j * b i) : ∃ c : P, ∀ i, b i = a i * c := by
  classical
  let : StrongNormalizationMonoid P := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid P := UniqueFactorizationMonoid.toNormalizedGCDMonoid P
  have nz : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact not_isUnit_zero (ha 0 fun i => by rw [h i])
  obtain ⟨i,hi⟩ := nz
  have g : IsUnit (univ.gcd a) := ha _ fun j => Finset.gcd_dvd (mem_univ j)
  have d : a i ∣ univ.gcd (fun j => b i * a j) := by
    refine Finset.dvd_gcd fun j _ => ?_
    rw [mul_comm,← he i j]
    exact dvd_mul_right _ _
  have d' : a i ∣ b i := (d.trans (Finset.gcd_mul_left' univ a (b i)).dvd).trans
    (by simpa using mul_dvd_mul_left (b i) (g.dvd : univ.gcd a ∣ 1))
  obtain ⟨c,hc⟩ := d'
  refine ⟨c,fun j => mul_left_cancel₀ hi ?_⟩
  rw [he i j,hc]
  ring

#print axioms top_mul
#print axioms top_ne
#print axioms drop
#print axioms ratio
end Erdos1107.Top
