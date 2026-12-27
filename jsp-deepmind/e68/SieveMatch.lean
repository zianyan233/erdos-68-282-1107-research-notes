import SieveWall
namespace E68.Sieve.Params
open Real
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Params ι)

omit [DecidableEq ι] in
theorem am (a b : ℝ) (x y : Point ι) :
    2*P.load a x * P.load b y ≤ P.load (a+b) (x+y) + P.load (a-b) (x-y) := by
  have he : P.load (a+b) (x+y) * P.load (a-b) (x-y) = (P.load a x*P.load b y)^2 := by
    simp only [load,←exp_add,sq]
    exact congrArg exp (by linear_combination -π * P.plane a b x y)
  have hh : (2*P.load a x*P.load b y)^2 ≤ (P.load (a+b) (x+y)+P.load (a-b) (x-y))^2 := by
    nlinarith only [sq_nonneg (P.load (a+b) (x+y)-P.load (a-b) (x-y)),he]
  exact le_of_sq_le_sq hh (add_nonneg (P.load_pos _ _).le (P.load_pos _ _).le)

omit [DecidableEq ι] in
theorem symmetry (a : ℝ) (x : Point ι) : P.load (-a) (-x) = P.load a x := by
  have hn : P.drift (-x) = - P.drift x := by
    simp [drift]
  rw [load,load,energy,energy,hn]
  simp only [norm,Pi.neg_apply,Int.cast_neg,neg_sq,neg_sub_neg,sub_sq_comm (P.drift x)]

omit [DecidableEq ι] in
theorem even (a : ℝ) : P.mass (-a) = P.mass a := by
  rw [mass,mass,←(Equiv.neg (Point ι)).tsum_eq (P.load (-a))]
  exact tsum_congr fun x => P.symmetry a x

theorem sandwich (a b : ℝ) (y : Point ι) :
    P.mass a * (2*P.load b y) ≤ P.mass (a+b) + P.mass (a-b) := by
  let p := Equiv.addRight y
  let m := Equiv.subRight y
  rw [mass,mass,mass,←p.tsum_eq (P.load (a+b)),←m.tsum_eq (P.load (a-b))]
  have hp : Summable (fun x => P.load (a+b) (p x)) := p.summable_iff.mpr (P.load_sum (a+b))
  have hm : Summable (fun x => P.load (a-b) (m x)) := m.summable_iff.mpr (P.load_sum (a-b))
  rw [←hp.tsum_add hm,←tsum_mul_right]
  apply ((P.load_sum a).mul_right _).tsum_le_tsum _ (hp.add hm)
  intro x
  rw [←mul_assoc,mul_comm (P.load a x)]
  exact P.am a b x y

#print axioms am
#print axioms even
#print axioms sandwich
end
end E68.Sieve.Params
