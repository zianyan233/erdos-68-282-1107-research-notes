import Pencils
/-! 固定三项和的重数：六次族。原题为四项，以下不是例外界。 -/
namespace Erdos1107.Sixth
open Nat

lemma sixth_id (b t : ℤ) :
    2*t^6 + (b^2-(t^2+b*t))^3 + (b^2+b*t-t^2)^3 = 2*b^6 := by ring

def fibre (b k : ℕ) : ℕ × ℕ × ℕ :=
  let t := 2*(k+1)
  (2*t^6, (b^2-(t^2+b*t))^3, (b^2+b*t-t^2)^3)

def Good (n : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  0 < x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧
  Full 3 x.1 ∧ Full 3 x.2.1 ∧ Full 3 x.2.2 ∧ x.1 + x.2.1 + x.2.2 = n

lemma fibre_ok {b k : ℕ} (hk : 6*(k+1)≤b) : Good (2*b^6) (fibre b k) := by
  let t := 2*(k+1)
  let y := b^2-(t^2+b*t)
  let z := b^2+b*t-t^2
  have ht : 0<t := by dsimp [t]; omega
  have hb : 3*t≤b := by dsimp [t]; omega
  have ht2 := Nat.pow_pos (n:=2) ht
  have hbt : 0<b*t := Nat.mul_pos (by omega) ht
  have h1 : 2*t^2<y := by
    dsimp [y]
    have h2 := Nat.mul_le_mul_right t hb
    have h3 := Nat.mul_le_mul_left b hb
    have hh : 2*t^2+(t^2+b*t)<b^2 := by nlinarith
    omega
  have h2 : y<z := by dsimp [y,z] at *; omega
  have h3 : 2*t^6<y^3 := by
    calc
      _ < (2*t^2)^3 := by
        rw [show (2*t^2)^3=8*t^6 by ring]
        have hh := Nat.pow_pos (n:=6) ht
        omega
      _ < y^3 := Nat.pow_lt_pow_left h1 (by decide)
  have h4 : Full 3 (2*t^6) := by
    rw [show 2*t^6=16*(2*(k+1)^2)^3 by dsimp [t]; ring]
    exact full_mul (full_of_le_full 3 16 (by decide : 3≤4) (full_pow 2 4)) (full_pow _ 3)
  refine ⟨Nat.mul_pos (by decide) (Nat.pow_pos ht), h3,
    Nat.pow_lt_pow_left h2 (by decide), h4, full_pow y 3,full_pow z 3,?_⟩
  change 2*t^6+y^3+z^3=2*b^6
  have hy : t^2+b*t≤b^2 := by dsimp [y] at h1; omega
  have hz : t^2≤b^2+b*t := by omega
  dsimp [y,z]
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [Int.natCast_sub hy,Int.natCast_sub hz]
  push_cast
  exact sixth_id _ _

/-- 若 6L ≤ b，则 2b⁶ 至少有 L 个不同的严格递增正三项解。 -/
theorem many (L b : ℕ) (h : 6*L≤b) :
    ∃ f : Fin L → ℕ × ℕ × ℕ, Function.Injective f ∧
      ∀ i, Good (2*b^6) (f i) := by
  refine ⟨fun i => fibre b i.val, ?_, fun i => fibre_ok (by omega)⟩
  intro i j hij
  have he := congrArg Prod.fst hij
  change 2*(2*(i.val+1))^6=2*(2*(j.val+1))^6 at he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt|heq|hgt
  · have hlt' := Nat.pow_lt_pow_left (show 2*(i.val+1)<2*(j.val+1) by omega) (by decide : 6≠0)
    omega
  · exact heq
  · have hgt' := Nat.pow_lt_pow_left (show 2*(j.val+1)<2*(i.val+1) by omega) (by decide : 6≠0)
    omega

theorem add_tail {n t : ℕ} {x : ℕ × ℕ × ℕ} (h : Good n x) (ht : Full 3 t) :
    SumOfRPowerful 3 (n+t) := by
  obtain ⟨_,_,_,h1,h2,h3,e⟩ := h
  exact (four_iff _).mpr ⟨_,_,_,_,h1,h2,h3,ht,congrArg (·+t) e⟩

#print axioms sixth_id
#print axioms many
#print axioms add_tail
end Erdos1107.Sixth
