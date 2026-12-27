import SlideSize
import SlidePick
namespace E68.Slide
open Finset E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1650000

variable {u : ℕ → ℕ} {K n T r H : ℕ} {Q : Row (Key K)}

def BlockCap (Q : Row (Key K)) (n r H : ℕ) :=
  ∀ i j, Small ((r.factorial:ℚ) * (Q i).coeff j) (H * mass n i)
def rate (K n T : ℕ) := T + (n+K) + dim K * (2*K)

theorem mix (hu : Fits u K n) (hp : 0 < K) (hb : BlockCap Q n r H)
    (a : Key K) (j : ℕ) :
    Small ((r.factorial:ℚ)*((Polynomial.X * ∑ i, Q i * C ((sys u K).A i a)).coeff j))
      ((dim K * (2*K))*H*mass n a) := by
  cases j with
  | zero => rw [coeff_X_mul_zero,mul_zero];exact Small.zero _
  | succ j =>
    rw [coeff_X_mul,finsetSum_coeff,mul_sum,
      show dim K * (2*K) * H * mass n a = (univ : Finset (Key K)).card * (H*(2*K*mass n a))
        by rw [card_univ,dim];ring]
    apply Small.sigma
    intro i _
    obtain ⟨l,he,hl⟩ := bounded_edge hu hp i a
    rw [coeff_mul_C,←mul_assoc]
    exact ((hb i j).mul he).mono (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hl)

theorem rise (hu : Fits u K n) (hp : 0 < K) (hb : BlockCap Q n r H)
    (hd : ∀ i, (Q i).natDegree ≤ T) : BlockCap (flow (sys u K) Q) n r (rate K n T * H) := by
  intro a j
  have hw : (sys u K).wt a ≤ n+K := by
    rw [sys]
    dsimp
    split
    · omega
    · exact Nat.add_le_add (hu _ (hk a)) (Nat.le_of_lt_succ a.val.2.isLt)
  have h1 : Small ((r.factorial:ℚ)*(Polynomial.X*derivative (Q a)).coeff j)
      (T*H*mass n a) := by
    have he : (Polynomial.X*derivative (Q a)).coeff j = (Q a).coeff j*j := by
      cases j <;> simp [coeff_X_mul,coeff_derivative]
    rw [he]
    by_cases hj : j ≤ T
    · rw [←mul_assoc,mul_comm _ (j:ℚ),mul_assoc T H]
      exact ((Small.nat _).mul (hb a j)).mono (Nat.mul_le_mul_right _ hj)
    · rw [coeff_eq_zero_of_natDegree_lt ((hd a).trans_lt (not_le.mp hj)),zero_mul,mul_zero]
      exact Small.zero _
  have h2 : Small ((r.factorial:ℚ)*(C ((sys u K).wt a:ℚ)*Q a).coeff j)
      ((n+K)*H*mass n a) := by
    rw [coeff_C_mul,mul_left_comm,mul_assoc (n+K) H]
    exact ((Small.nat _).mul (hb a j)).mono (Nat.mul_le_mul_right _ hw)
  rw [flow,coeff_sub,coeff_add,mul_sub,mul_add]
  exact ((h1.add (mix hu hp hb a j)).sub h2).mono (le_of_eq (by rw [rate];ring))

theorem initial (hp : 0 < K) (n : ℕ) {v : Slot K r → ℤ} (hv : ∀ x, |v x| ≤ H) :
    BlockCap (build v) n r (r.factorial * H) := by
  intro i j
  by_cases hj : j ≤ r
  · let x : Fin (r+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    obtain ⟨z,hz⟩ := Nat.factorial_dvd_factorial hj
    have he : (r.factorial:ℚ)*(build v i).coeff j = (z:ℚ)*v (i,x) := by
      have e := entry v i x
      change (build v i).coeff j = (↑(v (i,x)):ℚ)/j.factorial at e
      rw [e,hz,Nat.cast_mul]
      have ht : (j.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    rw [he]
    have hz' : z ≤ r.factorial := hz.symm ▸ Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
    have hs : Small (v (i,x):ℚ) H := ⟨v (i,x),rfl,hv _⟩
    exact ((Small.nat _).mul hs).mono ((Nat.mul_le_mul_right H hz').trans
        (Nat.le_mul_of_pos_right _ (mass_pos hp n i)))
  · rw [coeff_eq_zero_of_natDegree_lt ((built v i).trans_lt (not_le.mp hj)),mul_zero]
    exact Small.zero _

#print axioms rise
#print axioms initial
end
end E68.Slide
