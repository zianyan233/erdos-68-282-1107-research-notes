import VertOriginal
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1300000

def edgeB (q : ℤ) : Row
 | 0 => q
 | 1 => 1
 | _ => 0
def edgeJ (q M : ℤ) : Row
 | 1 => -(q*M+1)
 | 2 => -M
 | _ => 0
def edgeC (U q M : ℤ) : Row := fun i => edgeJ q M i - U*edgeB q i

theorem edgeDet (U q M : ℤ) :
    let B := edgeB q
    let c := edgeC U q M
    J U c B 1 * B 1 - J U c B 2 * B 0 = -1 ∧
    ∀ p d : ℤ, d ≠ 0 → ¬Factor 2 U c B p d := by
  dsimp only
  constructor
  · simp only [edgeB,edgeC,J,edgeJ];ring
  · intro p d hd hf
    have h1 := hf 1 (by decide)
    have h2 := hf 2 (by decide)
    simp only [J,edgeC,edgeJ,raise,edgeB] at h1 h2
    apply hd
    linarith only [h1,congrArg (fun t : ℤ => t*q) h2]

theorem edgeV (U q M : ℤ) (hq : q ≠ 0) (f : Ser) :
    put 2 (V U (edgeC U q M) (edgeB q) ((M:ℝ)+1/q)) f = C (1/(q:ℝ))*f^2 := by
  have h : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have he : (-(↑q*(M:ℝ)+1))+(M+1/(q:ℝ))*q = 0 := by field_simp;ring
  simp only [put,show 2+1=3 by rfl,sum_range_succ,sum_range_zero,V,re,J,
    edgeC,edgeB,edgeJ,raise,sub_add_cancel,Int.cast_zero,Int.cast_neg,Int.cast_add,
    Int.cast_mul,Int.cast_one,mul_zero,zero_add,map_zero,zero_mul,he,mul_one,
    neg_add_cancel_left]

theorem edgeCancel (L q M d U : ℝ) (hl : L ≠ 0) (hq : q ≠ 0) (hu : U ≠ 0)
    (he : U = (q*M+1)^2 - d) :
    let D := L*U
    let y := M+1/q
    let u := 1/L
    let v := u*y/D
    let w := U*d/(q^2*D^3)
    y*v-D*w=u^2/q^2 ∧ u^2/q + q*(D*w-y*v) = 0 := by
  dsimp only
  constructor <;> field_simp <;> linarith only [he]

#print axioms edgeDet
#print axioms edgeV
#print axioms edgeCancel
end
end E68.Vert
