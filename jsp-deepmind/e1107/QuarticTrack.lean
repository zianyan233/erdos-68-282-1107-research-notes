import QuarticStep
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Erdos1107.Twist

def run (f : Coeff) : ℕ → Point
  | 0 => ⟨1,1,1⟩
  | j+1 => step f (run f j)

theorem run_curve {h q s : ℤ} {f : Coeff} (hv : Valid h q s f) (n : ℕ) :
    Curve h q (run f n) := by
  induction n with
  | zero => simp [run,Curve]
  | succ j ih => exact advance hv ih

variable (K : Type) [Field K]

lemma projected {h q s : ℤ} {f : Coeff} (hv : Valid h q s f) (P : Point) :
    let T := step f P
    let H : K := h
    let Q : K := q
    let x : K := P.X
    let y : K := P.Y
    let z : K := P.Z
    let d := (Q-H)^2
    let a := (H+Q)^2+4*H*Q
    let t := 4*H*(H+Q)
    (s:K)*T.X = a*x*y+2*(H+Q)*(Q-H)*z ∧
    (s:K)*T.Y = d*y^2-t*x^2 ∧
    (s:K)^2*T.Z = (d*y^2+t*x^2)*a*z+4*H*(Q-H)*x*y*(d*x^2+4*Q*(H+Q)*y^2) := by
  have he := scale hv P
  have ex := congrArg (fun p : Point => (p.X:K)) he
  have ey := congrArg (fun p : Point => (p.Y:K)) he
  have ez := congrArg (fun p : Point => (p.Z:K)) he
  dsimp only [step,basic] at ex ey ez ⊢
  push_cast at ex ey ez ⊢
  exact ⟨ex.symm,ey.symm,ez.symm⟩

theorem track_h {h q s : ℤ} {f : Coeff} (hv : Valid h q s f)
    (hs : (s:K)≠0) (hh : (h:K)=0) (hq : (q:K)≠0) (j : ℕ) :
    let t := run f j
    (t.Y:K)≠0 ∧ (t.X:K)=(2*(j:K)+1)*t.Y ∧ (t.Z:K)=(t.Y:K)^2 := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    obtain ⟨hY,hX,hZ⟩ := ih
    obtain ⟨ex,ey,ez⟩ := projected K hv (run f j)
    rw [hh,hX,hZ] at ex ez
    rw [hh,hX] at ey
    dsimp only [run]
    push_cast
    have ey' : (s:K)*(step f (run f j)).Y=(q:K)^2*((run f j).Y:K)^2 := by
      rw [ey];ring
    refine ⟨?_,?_,?_⟩
    · exact right_ne_zero_of_mul (ey'.symm ▸ mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 2 hY))
    · apply mul_left_cancel₀ hs
      rw [ex,mul_left_comm (s:K),ey']
      ring
    · apply mul_left_cancel₀ (pow_ne_zero 2 hs)
      rw [ez,←mul_pow (s:K),ey']
      ring

theorem track_m {h q s : ℤ} {f : Coeff} (hv : Valid h q s f)
    (hs : (s:K)≠0) (hh : (h:K)= -q) (hq : (q:K)≠0) (h2 : (2:K)≠0) (j : ℕ) :
    let t := run f j
    (t.Y:K)≠0 ∧ (t.X:K)=(-1:K)^j*t.Y ∧
    (t.Z:K)=(-1:K)^j*(2*(j:K)+1)*(t.Y:K)^2 := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    obtain ⟨hY,hX,hZ⟩ := ih
    obtain ⟨ex,ey,ez⟩ := projected K hv (run f j)
    rw [hh,hX,hZ] at ex
    rw [hh,hX] at ey
    rw [hh,hX,hZ,mul_pow ((-1:K)^j),←pow_mul,mul_comm j,pow_mul,neg_one_sq,one_pow] at ez
    dsimp only [run]
    push_cast
    have ey' : (s:K)*(step f (run f j)).Y=(2*(q:K))^2*((run f j).Y:K)^2 := by
      rw [ey];ring
    refine ⟨?_,?_,?_⟩
    · exact right_ne_zero_of_mul
        (ey'.symm ▸ mul_ne_zero (pow_ne_zero 2 (mul_ne_zero h2 hq)) (pow_ne_zero 2 hY))
    · apply mul_left_cancel₀ hs
      rw [ex,mul_left_comm (s:K),ey',pow_succ]
      ring
    · apply mul_left_cancel₀ (pow_ne_zero 2 hs)
      rw [ez,mul_left_comm ((s:K)^2),←mul_pow (s:K),ey',pow_succ]
      ring

#print axioms run_curve
#print axioms projected
#print axioms track_h
#print axioms track_m
end Erdos1107.Twist
