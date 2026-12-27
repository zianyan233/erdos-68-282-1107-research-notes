import ShortMass
/-! BS：给出固定节省和包含所有裕量的可核验有限判据。不假装已形式化外部解析输入。 -/
namespace Erdos1107.Short
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open Finset
open scoped Classical ArithmeticFunction
variable {G : Type*} [CommGroup G] [Fintype G]

theorem gap {X d L H J : ℝ}
    (hX : 0 < X) (hd : 0 < d) (hL : 0 < L) (hH : 0 < H)
    (hJ : J ≤ 3*L/3^200) :
    (3.1*d/H)*X*(0.0061*L) + ((36.1/H)*X*(0.0061*d*L) +
    (H*((3^13*d/H*X)*(3^180/H*J)) + H*((3^180*d/H*X)*(3^13/H*J)))) <
      0.249*X*d*L/H := by
  calc
    _ = X*d/H * ((3.1+36.1)*0.0061*L + 2*3^193*J) := by field_simp; ring
    _ < X*d/H * (0.249*L) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have h := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 2*3^193)
      norm_num at h
      norm_num
      linarith only [hL,h]
    _ = _ := by ring

theorem short_coset (W : Finset ℕ) {R : ℕ} {c : ℕ → G} {g : G}
    {X Y Z T U d L : ℝ} (hY : 0 < Y) (hXY : Y ≤ X)
    (hd : 0 < d) (hL : 0 < L) (hJ : 1+(Real.log X-Real.log Y) ≤ 3*L/3^200)
    (hT : 0 ≤ T) (ht : T*T ≤ X) (hU : 0 ≤ U) (hu : U*Z ≤ X)
    (hc : ∀ u v, good R u → good R v → c (u*v) = c u*c v)
    (hw : ∀ m ∈ W, good R m ∧ c m = g ∧ (m:ℝ) ≤ X)
    (h1 : cap R c (fun u => Λ u) Z X (3^180/(Fintype.card G:ℝ)))
    (h2 : cap R c (fun _ => 1) T X (3^13*d/(Fintype.card G:ℝ)))
    (h3 : cap R c (fun u => Λ u) T X (3^13/(Fintype.card G:ℝ)))
    (h4 : cap R c (fun _ => 1) Z X (3^180*d/(Fintype.card G:ℝ)))
    (h5 : cap R c (fun _ => 1) U X (3.1*d/(Fintype.card G:ℝ)))
    (h6 : cap R c (fun u => Λ u) U X (36.1/(Fintype.card G:ℝ)))
    (h7 : recipCap R (fun u => Λ u) Z (0.0061*L))
    (h8 : recipCap R (fun _ => 1) Z (0.0061*d*L))
    (h9 : 0.249*X*d*L/(Fintype.card G:ℝ) ≤ ∑ m ∈ W, Real.log m) :
    short R c g Y := by
  have hH : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine coverage (pairs W) hY hXY hT ht hU hu (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hc (pairs_hit hc hw) h1 h2 h3 h4 h5 h6 h7 h8 ?_
  rw [log_mass]
  unfold inside
  exact (gap (hY.trans_le hXY) hd hL hH hJ).trans_le h9

#print axioms gap
#print axioms short_coset
end
end Erdos1107.Short
