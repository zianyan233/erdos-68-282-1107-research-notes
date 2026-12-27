import HeadLift

/-! 统一门槛和不依赖 -2 分裂性的无穷多参数入口。 -/
namespace Erdos1107.Heads
open Nat

def Bound := 1152*22*16^7

lemma budget {r b y : ℕ} (_hb : 0<b) (he : y+r^2=12*b^2) :
    cut r b y ≤ Bound*M r b^29 := by
  obtain ⟨_,_,e1,e2,e3,e4,e5,_⟩ := geom r b y he
  let m := M r b
  have u : 2*(A r b*b) ≤ m := by change 2*(A r b*b) ≤ M r b;omega
  have v : V r b≤4*m := by unfold m;omega
  have hy : y≤2*m := by unfold m;omega
  have d : D r b≤2*m := by unfold m D M;omega
  have h : R r b≤8*m^2 := by
    calc
      _ ≤ 32*(A r b*b)^2 := by omega
      _ = 8*(2*(A r b*b))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
  have hw : W r b y≤16*m^3 := calc
    _ = 2*(2*(A r b*b))*(y*V r b) := by unfold W;ring
    _ ≤ 2*m*(2*m*(4*m)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ u) (Nat.mul_le_mul hy v)
    _ = _ := by ring
  have hs : S r b (y*V r b) ≤ 22*m^3 := calc
    _ = 2*m+V r b+W r b y := by unfold S W m;rw [e3]
    _ ≤ 6*m+16*m^3 := Nat.add_le_add (by omega) hw
    _ ≤ 6*m^3+16*m^3 := Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.le_self_pow (by decide : 3≠0) _)) _
    _ = _ := by ring
  have hk : K r b ≤ 1152*m^5 := calc
    _ ≤ 9*(2*m)*(8*m^2)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ d)
      (Nat.pow_le_pow_left h _)
    _ = _ := by ring
  calc
    _ ≤ 1152*m^5*(22*m^3)*(16*m^3)^7 :=
      Nat.mul_le_mul (Nat.mul_le_mul hk hs) (Nat.pow_le_pow_left hw _)
    _ = _ := by unfold m Bound;ring

theorem positive {a b H : ℕ} (hb : 0<b) (hlo : 3*b<a) (hhi : a^2<6*a*b+3*b^2)
    (fa : Full 3 a) (fb : Full 3 b) (hc : a.Coprime b) (h2 : 2 ∣ a*b)
    (h3 : Coprime 3 (a*b)) (hH : Bound*(a^2-3*b^2)^29<H) :
    Flex.PositiveFour ((a^2-3*b^2)*H^4) := by
  obtain ⟨r,hr,rfl⟩ := (show ∃ r, 0<r ∧ a=r+3*b from ⟨a-3*b,by omega,by omega⟩)
  have hl : r^2<12*b^2 := by nlinarith
  obtain ⟨y,hy,he⟩ := (show ∃ y, 0<y ∧ y+r^2=12*b^2 from
    ⟨12*b^2-r^2,by omega,by omega⟩)
  rw [show (r+3*b)^2-3*b^2=M r b by
    rw [show (r+3*b)^2=M r b+3*b^2 by unfold M;ring];omega] at hH ⊢
  exact lift hr hb hy he fa fb hc h2 h3 ((budget hb he).trans_lt hH)

theorem nonsplit {H : ℕ} (hH : Bound*215269^29<H) :
    SumOfRPowerful 3 (215269*H^4) := by
  exact Flex.positive_goal (positive (a:=8^3) (b:=5^3) (by decide) (by decide)
    (by decide) (full_pow 8 3) (full_pow 5 3) (by decide) (by decide) (by decide) hH)

#print axioms budget
#print axioms positive
#print axioms nonsplit
end Erdos1107.Heads
