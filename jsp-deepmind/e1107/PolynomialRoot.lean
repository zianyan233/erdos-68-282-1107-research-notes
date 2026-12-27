import CloudHit

/-! 对每个 z=243 L x，写出模 (A C² z³-1)⁵ 的一个立方根，直接计算根类。 -/
namespace Erdos1107.Flex.Horner
open Nat

def E (y : ℕ) :=
  206+188*y+435*y^2+320*y^3+110*y^4

def J (y : ℕ) :=
  20618357+27611095*y+69124675*y^2+98755545*y^3+112554050*y^4+
    106982750*y^5+76920900*y^6+36635500*y^7+10285000*y^8+1331000*y^9

def root (A C L x y : ℕ) := A*C*243*(L*x)^2*E y

theorem fifth (y : ℕ) :
    (y+1+1)^2*E y^3=243^3+(y+1)^5*J y := by unfold E J; ring

theorem cleared {A C L x y : ℕ} (he : y+1+1=A*C^2*(243*L*x)^3) :
    243^3*(C*root A C L x y^3) = A*(243^3+(y+1)^5*J y) := by
  rw [← fifth y,he]
  unfold root
  ring

theorem root_class {A C L x y : ℕ} (he : y+1+1=A*C^2*(243*L*x)^3) :
    C*root A C L x y^3 ≡ A [MOD (y+1)^5] := by
  have hd : 243 ∣ (y+1)+1 := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide : 3≠0)) _
  have hp : (y+1).Coprime 243 := (Nat.coprime_self_add_right.mpr
    (Nat.coprime_one_right (y+1))).of_dvd_right hd
  apply Nat.ModEq.cancel_left_of_coprime (c:=243^3) (hp.pow 5 3)
  rw [cleared he,mul_comm (243^3) A]
  apply ModEq.mul_left
  have h0 := modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right ((y+1)^5) (J y))
  simpa only [add_zero] using h0.add_left (243^3)

theorem leaf {A C L x y s t u : ℕ}
    (he : y+1+1=A*C^2*(243*L*x)^3)
    (ht : t+s*(y+1)^5 ≡ u*root A C L x y [MOD L*(y+1)^5]) :
    t ≡ s [MOD L] ∧ A*u^3 ≡ C*t^3 [MOD (y+1)^5] ∧
      y+1+1 ≡ 0 [MOD L] := by
  have hd : L ∣ y+1+1 := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by decide : 3≠0)) _
  have hf : L ∣ root A C L x y := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide : 2≠0)) _) _
  have e : t+s*(y+1)^5 ≡ 0 [MOD L] :=
    (ht.of_dvd (dvd_mul_right _ _)).trans (modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right hf _))
  have e1 : y+1+1 ∣ 1+(y+1)^5 := by
    refine ⟨1+2*y+4*y^2+3*y^3+y^4,?_⟩
    ring
  have e2 : s+s*(y+1)^5 ≡ 0 [MOD L] := by
    rw [← show s*(1+(y+1)^5) = s+s*(y+1)^5 by ring]
    exact modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (hd.trans e1) _)
  have h0 := modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left ((y+1)^5) s)
  have h1 : t ≡ u*root A C L x y [MOD (y+1)^5] := by
    have h2 := (h0.add_left t).symm.trans (ht.of_dvd (dvd_mul_left _ _))
    simpa only [add_zero] using h2
  refine ⟨ModEq.add_right_cancel' _ (e.trans e2.symm),?_,modEq_zero_iff_dvd.mpr hd⟩
  apply ((root_class he).symm.mul_right (u^3)).trans
  rw [show C*root A C L x y^3*u^3 = C*(u*root A C L x y)^3 by ring]
  exact (h1.symm.pow 3).mul_left C

#print axioms fifth
#print axioms cleared
#print axioms root_class
#print axioms leaf
end Erdos1107.Flex.Horner
