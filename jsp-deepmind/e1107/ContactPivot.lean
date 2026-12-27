import ContactReduction
import FlexWeight

/-! 取 w 模 n，使两个分母和尾项的首系数同时可逆。 -/
namespace Erdos1107.Contact
section
variable {R : Type} [CommRing R]
def B₀ (w : R) := -w^2-w
def A₀ (b : R) := 1-5*1+6*b
def Q₀ (b : R) := (b+1)*(b-1)
def E₀ (b : R) := (b-1)*((1+1)*b-1*(1-1))
def K₀ (b : R) := (1+1)*b^3-3*1^2*b^2+3*1^2*(1-1)*b-1^2*(1-1)^2
def J₀ (w : R) :=
  let b := B₀ w
  3*(E₀ b*(A₀ b)^2-(Q₀ b)^2*A₀ b)*w+K₀ b*(A₀ b)^2-(Q₀ b)^3

lemma pivot_one : A₀ (B₀ (1:R))= -16 ∧ J₀ (1:R)=2453 := by
  unfold J₀ K₀ E₀ Q₀ A₀ B₀
  constructor <;> ring

lemma pivot_two : A₀ (B₀ (2:R))= -40 ∧ J₀ (2:R)=193525 := by
  unfold J₀ K₀ E₀ Q₀ A₀ B₀
  constructor <;> ring
end

open Nat

lemma all_unit {n : ℕ} (hn : 0<n) (a : ZMod n)
    (h : ∀ p : ℕ, p.Prime → ∀ hd : p ∣ n, IsUnit (ZMod.castHom hd (ZMod p) a)) :
    IsUnit a := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← ZMod.natCast_zmod_val a,ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp ha hd
  have u := h p hp hd
  rw [← ZMod.natCast_zmod_val a,map_natCast,ZMod.isUnit_iff_coprime] at u
  exact (hp.coprime_iff_not_dvd.mp u.symm) ha

lemma pivot {n : ℕ} (hn : 0<n) (ho : Coprime 2 n) :
    ∃ w : ZMod n, IsUnit w ∧ IsUnit (A₀ (B₀ w)) ∧ IsUnit (J₀ w) := by
  obtain ⟨v,h1,h2⟩ := Nat.chineseRemainder (Flex.out_coprime n 2453) 1 2
  suffices h : IsUnit ((v:ZMod n)*A₀ (B₀ (v:ZMod n))*J₀ (v:ZMod n)) by
    exact ⟨v,isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h),
      isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h),isUnit_of_mul_isUnit_right h⟩
  apply all_unit hn
  intro p hp hd
  have hu : Coprime 2 p := ho.of_dvd_right hd
  have hk (u : ℕ) (hu : u.Coprime p) : IsUnit (u : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hu
  have eq : ZMod.castHom hd (ZMod p) ((v:ZMod n)*A₀ (B₀ (v:ZMod n))*J₀ (v:ZMod n)) =
      (v:ZMod p)*A₀ (B₀ (v:ZMod p))*J₀ (v:ZMod p) := by
    simp only [J₀,K₀,E₀,Q₀,A₀,B₀,map_mul,map_add,map_sub,map_neg,map_pow,map_one,
      map_natCast,map_ofNat]
  rw [eq]
  by_cases h : p ∣ 2453
  · have hv : (v:ZMod p)=2 := by simpa using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h2.of_dvd h)
    rw [hv,pivot_two.1,pivot_two.2]
    exact ((by simpa using hk 2 hu : IsUnit (2:ZMod p)).mul
      (by simpa using (hk 40 ((by decide : Coprime 40 2453).of_dvd_right h)).neg :
        IsUnit (-40:ZMod p))).mul
        (by simpa using hk 193525 ((by decide : Coprime 193525 2453).of_dvd_right h))
  · have hv : (v:ZMod p)=1 := by simpa using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h1.of_dvd (Flex.in_out hp hn hd h))
    rw [hv,pivot_one.1,pivot_one.2,one_mul]
    exact (by simpa using (hk 16 (show Coprime (2^4) p from hu.pow_left 4)).neg :
      IsUnit (-16:ZMod p)).mul (by simpa using hk 2453 (hp.coprime_iff_not_dvd.mpr h).symm)

#print axioms pivot_one
#print axioms pivot_two
#print axioms all_unit
#print axioms pivot
end Erdos1107.Contact
