import FlexSelect
namespace Erdos1107.Flex
open Nat

def height (j : ℕ) := (10*(j+1))^40

lemma poly_size (j : ℕ) : S j ≤ (10*(j+1))^5 ∧ F j ≤ (10*(j+1))^6 := by
  unfold S F b
  constructor <;> nlinarith only [Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3),
    Nat.zero_le (j^4),Nat.zero_le (j^5),Nat.zero_le (j^6)]

lemma height_info {j m T : ℕ} (hj : 0<j) (hT : height j ≤ T) :
    100≤T ∧ b j+1≤T ∧ B j m≤T ∧ 2*w j m*(F j+S j*(j+1))≤T := by
  let X := 10*(j+1)
  have hx : 10≤X := by dsimp [X]; omega
  have h1 : (1:ℕ)≤X := by omega
  have h2 : 100≤X^2 := Nat.pow_le_pow_left hx 2
  have h3 : 4≤X^4 := by
    have := Nat.le_self_pow (by decide : 4 ≠ 0) X
    omega
  have exp (s : ℕ) (hs : s≤40) : X^s≤T :=
    (Nat.pow_le_pow_right h1 hs).trans hT
  have hxT := exp 1 (by decide)
  rw [pow_one] at hxT
  obtain ⟨hs,hf⟩ := poly_size j
  have hwp : w j m ≤ X^30 := by
    have z := Nat.le_of_dvd (Spos hj) (out_dvd (S j) (2*m))
    change (out (S j) (2*m))^6 ≤ X^30
    exact (Nat.pow_le_pow_left (z.trans hs) 6).trans (by rw [←pow_mul])
  have hb : b j+1≤X := by dsimp [b,X];omega
  refine ⟨h2.trans (exp 2 (by decide)),hb.trans hxT,?_,?_⟩
  · exact (Nat.mul_le_mul hwp hs).trans (by
      change X^30*X^5≤T
      rw [←pow_add]
      exact exp _ (by decide))
  · have he : F j+S j*(j+1) ≤ X^6+X^6 :=
      Nat.add_le_add hf ((Nat.mul_le_mul hs (show j+1≤X by dsimp [X];omega)).trans (by
        change X^5*X ≤ X^6
        rw [_root_.pow_succ X 5]))
    calc
      _ ≤ 2*X^30*(X^6+X^6) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hwp) he
      _ = 4*X^36 := by ring
      _ ≤ X^4*X^36 := Nat.mul_le_mul_right _ h3
      _ ≤ _ := by rw [←pow_add];exact exp _ (by decide)

def base (j m H D v : ℕ) := w j m * D^5 * (F j*(H*D)+S j*v)

lemma base_step (j m H D v u : ℕ) :
    base j m H D (v+u) = base j m H D v + B j m*D^5*u := by
  unfold base B
  ring

lemma base_small {j m H D T l : ℕ} (hk : 0<H*D) (hl : l≤j*(H*D))
    (hw : 2*w j m*(F j+S j*(j+1))≤T) (h1 : H*T*D^6≤m) :
    2*base j m H D (l+1) ≤ m := by
  have hv : l+1≤(j+1)*(H*D) := by rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ 2*(w j m*D^5*(F j*(H*D)+S j*((j+1)*(H*D)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ hv)))
    _ = H*(2*w j m*(F j+S j*(j+1)))*D^6 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)).trans h1

lemma base_mod (j m H D v : ℕ) :
    base j m H D v ≡ w j m*F j*H*D^6 [MOD B j m] := by
  rw [show base j m H D v=w j m*F j*H*D^6+B j m*(D^5*v) by unfold base B;ring]
  simpa only [add_zero] using
    (modEq_zero_iff_dvd.mpr (dvd_mul_right (B j m) (D^5*v))).add_left (w j m*F j*H*D^6)

#print axioms height_info
#print axioms base_small
#print axioms base_mod
end Erdos1107.Flex
