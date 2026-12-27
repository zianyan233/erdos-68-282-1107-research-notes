import BalancedProgress
/-! AZ：变权四项，差与起点真正互素。 -/
namespace Erdos1107.UnitPencil
open Nat

def X (v : ℕ) := 200*v+21
def P {R : Type} [CommSemiring R] (x : R) := 245*x^6+1455*x^4+3000*x^2+2176
def H (v : ℕ) := P (X v)/4
def U (x : ℕ) := 3*x^4-(x^2+16)
def L (v : ℕ) := 300*X v*U (X v)

theorem scale (v : ℕ) : 4*H v=P (X v) := by
  have hx : X v ≡ 1 [MOD 4] := by unfold Nat.ModEq X; omega
  have hp : P (X v) ≡ P 1 [MOD 4] :=
    ((((hx.pow 6).mul_left 245).add ((hx.pow 4).mul_left 1455)).add
      ((hx.pow 2).mul_left 3000)).add_right 2176
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (show P (X v)%4=P (1:ℕ)%4 from hp))

lemma Upos (v : ℕ) : (X v)^2+16<3*(X v)^4 := by
  have h : 21≤X v := by unfold X; omega
  have h2 := Nat.pow_le_pow_left h 2
  nlinarith [sq_nonneg ((X v)^2-1 : ℤ)]

theorem Lpos (v : ℕ) : 0<L v := by
  unfold L
  have hu : 0<U (X v) := Nat.sub_pos_of_lt (Upos v)
  have hx : 0<X v := by unfold X; omega
  positivity

theorem bez (x : ℤ) : (161701-65055*x^2)*P x +
    (21670760+20117035*x^2+5312825*x^4)*(3*x^4-(x^2+16)) = 5129216 := by
  unfold P
  ring

theorem support {p v : ℕ} (hp : p.Prime) (hh : p ∣ H v) (hl : p ∣ L v) :
    p ∣ 3348352204800 := by
  change p ∣ 300*X v*U (X v) at hl
  have hd : p ∣ P (X v) := (scale v) ▸ dvd_mul_of_dvd_right hh 4
  rw [show 3348352204800=300*2176*5129216 by decide]
  rcases hp.dvd_mul.mp hl with h|h
  · apply dvd_mul_of_dvd_left
    rcases hp.dvd_mul.mp h with h|h
    · exact dvd_mul_of_dvd_left h _
    · have hv (j : ℕ) (hj : j≠0) (k : ℕ) : p ∣ k*(X v)^j :=
        dvd_mul_of_dvd_right (dvd_pow h hj) k
      exact dvd_mul_of_dvd_right ((Nat.dvd_add_iff_right
        (dvd_add (dvd_add (hv 6 (by decide) 245) (hv 4 (by decide) 1455))
          (hv 2 (by decide) 3000))).mpr hd) _
  · apply dvd_mul_of_dvd_right
    have hd' : (p:ℤ) ∣ P (↑(X v) : ℤ) := by unfold P at *; exact_mod_cast hd
    have h' : (p:ℤ) ∣ (↑(U (X v)) : ℤ) := by exact_mod_cast h
    unfold U at h'
    rw [Int.natCast_sub (Upos v).le] at h'
    push_cast at h'
    have hr : (p:ℤ) ∣ 5129216 := by
      rw [←bez (X v)]
      exact dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right h' _)
    exact_mod_cast hr

theorem unit (m : ℕ) : Coprime (H (255459*m)) (L (255459*m)) := by
  have hx : X (255459*m) ≡ X 0 [MOD 4*2554590] := by unfold Nat.ModEq X; omega
  have hp : P (X (255459*m)) ≡ P (X 0) [MOD 4*2554590] :=
    ((((hx.pow 6).mul_left 245).add ((hx.pow 4).mul_left 1455)).add
      ((hx.pow 2).mul_left 3000)).add_right 2176
  rw [←scale,←scale] at hp
  have he : H (255459*m) ≡ H 0 [MOD 2554590] :=
    Nat.ModEq.mul_left_cancel' (by decide : 4≠0) hp
  have hc : Coprime (H (255459*m)) 2554590 := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
    rw [show H (255459*m)%2554590=H 0%2554590 from he]
    decide
  refine coprime_of_dvd fun p pp hd hl => ?_
  have hb := support pp hd hl
  have hpow : p ∣ 2554590^19 := dvd_trans hb (by decide)
  exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hd hpow (hc.pow_right 19)

#print axioms scale
#print axioms Lpos
#print axioms bez
#print axioms support
#print axioms unit
end Erdos1107.UnitPencil
