import NormSize
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

namespace E68.Normalize
open Polynomial Finset
set_option maxHeartbeats 990000

def poly {D N : ℕ} (x : Fin (D+1) → Fin N) := ofFn (D+1) (fun i => ((x i).val:ℤ))

theorem poly_inj {D N : ℕ} : Function.Injective (@poly D N) := by
  intro x y h
  have he := injective_ofFn (D+1) h
  funext i
  apply Fin.ext
  exact_mod_cast congrFun he i

theorem poly_deg {D N : ℕ} (x : Fin (D+1) → Fin N) : (poly x).natDegree ≤ D :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ D+1) _)

theorem poly_ht {D N : ℕ} (x : Fin (D+1) → Fin N) : ht (poly x) N := by
  intro i
  by_cases hi : i < D+1
  · rw [poly, ofFn_coeff_eq_val_of_lt _ hi,abs_of_nonneg (by positivity)]
    exact_mod_cast (x ⟨i,hi⟩).isLt.le
  · rw [poly, ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),abs_zero]
    exact Int.natCast_nonneg N

theorem box_hit {A : Type} [Fintype A] {r M : ℕ} (f : A → Fin r → ℤ)
    (h : ∀ x i, |f x i| ≤ M) (hcard : (2*M+1)^r < Fintype.card A) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  let g : A → Fin r → Fin (2*M+1) := fun x i => ⟨(f x i+M).toNat, by
    have hh := abs_le.mp (h x i);omega⟩
  have hc : Fintype.card (Fin r → Fin (2*M+1)) < Fintype.card A := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using hcard
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  refine ⟨x,y,hne,?_⟩
  funext i
  have h1 := abs_le.mp (h x i)
  have h2 := abs_le.mp (h y i)
  have hh : (f x i+M).toNat = (f y i+M).toNat := congrArg Fin.val (congrFun he i)
  omega

theorem deg_limit {P U : ℤ[X]} {μ D : ℕ} (hp : P.natDegree ≤ D)
    (hu : U.natDegree = μ) (t : ℕ) : (P * U ^ t).natDegree ≤ t*μ+D := by
  apply (natDegree_mul_le).trans
  rw [natDegree_pow,hu]
  omega

theorem small_pair {U V : ℤ[X]} {μ D H N T t : ℕ}
    (hu : U.natDegree = μ) (hv : V.natDegree = μ)
    (hu0 : U ≠ 0) (hU : len U ≤ T) (hV : len V ≤ T)
    (hH : H < t*μ)
    (hs : (2*(2*N*T^t)+1)^(D+H+1) < N ^ (D+1) * N ^ (D+1)) :
    ∃ Q P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ D ∧ Q.natDegree ≤ D ∧
      ht P (2*N) ∧ ht Q (2*N) ∧ (Q * U ^ t - P * V ^ t).natDegree + H < t*μ := by
  let A := (Fin (D+1) → Fin N) × (Fin (D+1) → Fin N)
  let f : A → Fin (D+H+1) → ℤ := fun x i =>
    (poly x.1 * U ^ t - poly x.2 * V ^ t).coeff (t*μ-H+i.val)
  have hf (x : A) (i : Fin (D+H+1)) : |f x i| ≤ (↑(2*N*T^t:ℕ):ℤ) := by
    have h := ((poly_ht x.1).powMul hU t).sub ((poly_ht x.2).powMul hV t)
    push_cast
    rw [mul_assoc]
    exact h _
  have hc : (2*(2*N*T^t)+1)^(D+H+1) < Fintype.card A := by
    simpa only [A,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using hs
  obtain ⟨x,y,hne,he⟩ := box_hit f hf hc
  let Q := poly x.1 - poly y.1
  let P := poly x.2 - poly y.2
  have hp : P.natDegree ≤ D := (natDegree_sub_le _ _).trans (max_le (poly_deg _) (poly_deg _))
  have hq : Q.natDegree ≤ D := (natDegree_sub_le _ _).trans (max_le (poly_deg _) (poly_deg _))
  have htop : (Q * U ^ t - P * V ^ t).natDegree ≤ t*μ+D :=
    (natDegree_sub_le _ _).trans (max_le (deg_limit hq hu t) (deg_limit hp hv t))
  have hgap : (Q * U ^ t - P * V ^ t).natDegree + H < t*μ := by
    by_contra! hg
    let j := (Q * U ^ t - P * V ^ t).natDegree
    let i : Fin (D+H+1) := ⟨j - (t*μ-H),by dsimp only [j];omega⟩
    have hi : t*μ-H+i.val = j := by dsimp only [i,j];omega
    have hz : (Q * U ^ t - P * V ^ t).coeff j = 0 := by
      have hh := congrFun he i
      dsimp only [f] at hh
      rw [hi,coeff_sub,coeff_sub] at hh
      dsimp only [Q,P]
      rw [sub_mul,sub_mul,coeff_sub,coeff_sub,coeff_sub]
      omega
    have hz' : Q * U ^ t - P * V ^ t = 0 := leadingCoeff_eq_zero.mp hz
    rw [hz',natDegree_zero] at hg;omega
  refine ⟨Q,P,?_,hp,hq,(poly_ht _).sub (poly_ht _),(poly_ht _).sub (poly_ht _),hgap⟩
  intro hz
  have hq0 : Q ≠ 0 := by
    intro h0
    exact hne (Prod.ext (poly_inj (sub_eq_zero.mp h0)) (poly_inj (sub_eq_zero.mp hz)))
  rw [hz,zero_mul,sub_zero,natDegree_mul hq0 (pow_ne_zero t hu0),natDegree_pow,hu] at hgap
  omega

#print axioms box_hit
#print axioms small_pair
end E68.Normalize
