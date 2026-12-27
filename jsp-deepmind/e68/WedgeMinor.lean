import WedgeLock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace E68.Wedge
open Finset Matrix
set_option maxHeartbeats 1200000
variable {l m : ℕ} {d : ℕ} {a : ℤ}

theorem transfer (A B C : Matrix (Fin l) (Fin l) ℤ) (w : Fin l → ℤ)
    (hw : ∀ i, w i ≠ 0)
    (h : A * diagonal w * B = (d:ℤ)^m • (diagonal w * C)) :
    (d:ℤ)^(m*l) ∣ A.det * B.det := by
  have he := congrArg det h
  rw [det_mul,det_mul,det_smul,det_mul,Fintype.card_fin,←pow_mul] at he
  refine ⟨C.det,?_⟩
  have hn : (diagonal w).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => hw i
  apply mul_left_cancel₀ hn
  rw [←mul_assoc, mul_comm _ A.det, he]
  ring

theorem rare (A B C : Matrix (Fin l) (Fin l) ℤ) (w : Fin l → ℤ)
    (hw : ∀ i, w i ≠ 0)
    (h : ∀ i j, (d:ℤ) ∣ A i j - if i=j then a else 0)
    (F : Matrix (Fin l) (Fin l) ℚ)
    (hF : ∀ i j, (A i j:ℚ) * w j = ((d:ℚ)^m * w i)*F i j)
    (hB : F * B.map (Int.castRingHom ℚ) = C.map (Int.castRingHom ℚ)) :
    (d:ℤ)^(m*l) ∣ (GCDMonoid.gcd (d:ℤ) a)^(l*(m*l))*B.det := by
  apply lock A h
  apply transfer A B C w hw
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
  simp only [mul_diagonal]
  have hj := congrArg (fun X : Matrix (Fin l) (Fin l) ℚ => X i j) hB
  dsimp only [Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom] at hj
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←hj,←mul_assoc,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [hF, mul_assoc]

#print axioms transfer
#print axioms rare
end E68.Wedge
