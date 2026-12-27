import Pencils

/-! AC2：目标约 v^12、差约 v^5 的四项无遗漏等差列。 -/
namespace Erdos1107.ShortStep
open Nat

def head (v : ℕ) : ℕ :=
  let r := v^2-1
  24893568*v^4*(53417+250733*r+469224*r^2+410571*r^3+151263*r^4)
def step (v : ℕ) : ℕ := 2240421120*v^3*(7*v^2-4)

theorem pell (v s : ℕ) (h : s^2+3=7*v^2) :
    (8*s+21*v)^2+3=7*(3*s+8*v)^2 := by
  nlinarith

theorem arbitrarily_large (L : ℕ) :
    ∃ v s : ℕ, L<v ∧ s^2+3=7*v^2 := by
  induction L with
  | zero => exact ⟨1,2,by decide,by decide⟩
  | succ L ih =>
    obtain ⟨v,s,hv,h⟩ := ih
    exact ⟨_,_,by show L+1 < 3*s+8*v; omega,pell v s h⟩

def mid (v j : ℤ) := 12348*v^2*(v^2-1)+6615*v^2+1680+9*j*(14*v-j)

set_option maxHeartbeats 1200000 in
theorem pencil (v s j : ℤ) (h : s^2+3=7*v^2) :
    81*(3*j^2+1225*v^2-560)^3+
      (mid v j-126*v*s*(7*v-j))^3+(mid v j+126*v*s*(7*v-j))^3+
      (441*v^2+1680-9*j*(28*v+j))^3 =
    24893568*v^4*(53417+250733*(v^2-1)+469224*(v^2-1)^2+
      410571*(v^2-1)^3+151263*(v^2-1)^4)+2240421120*v^3*(7*v^2-4)*j := by
  unfold mid
  linear_combination
    6*(12348*v^2*(v^2-1)+6615*v^2+1680+9*j*(14*v-j))*(126*v*(7*v-j))^2*h

theorem progress (v s j : ℕ) (hv : 0<v) (hs : s^2+3=7*v^2) (hj : j≤v) :
    SumOfRPowerful 3 (head v+step v*j) := by
  let m := 12348*v^2*(v^2-1)+6615*v^2+1680+9*j*(14*v-j)
  let d := 126*v*s*(7*v-j)
  let u := 3*j^2+1225*v^2-560
  let w := 441*v^2+1680-9*j*(28*v+j)
  have hv2 : 1≤v^2 := Nat.one_le_pow 2 v hv
  have hv' : v≤v^2 := by nlinarith
  have hs' : s≤3*v := by
    by_contra! hn
    nlinarith
  have hd : d≤2646*v^3 := by
    calc
      d ≤ 126*v*(3*v)*(7*v) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs') (Nat.sub_le _ _)
      _ = _ := by ring
  have hdm : d≤m := by
    have he := Nat.mul_le_mul_left (2646*v^2) (show v≤(v^2-1)+1 by omega)
    dsimp [m]
    nlinarith [show 0≤v^2*(v^2-1) by omega]
  have hu : 560≤3*j^2+1225*v^2 := by omega
  have hw : 9*j*(28*v+j)≤441*v^2+1680 := by nlinarith
  have hh : Full 3 (81*u^3) := by
    apply full_mul _ (full_pow u _)
    exact full_of_le_full 3 _ (show 3≤4 by decide) (full_pow 3 4)
  refine (four_iff _).mpr ⟨_,_,_,_,hh,full_pow (m-d) 3,full_pow (m+d) 3,full_pow w 3,?_⟩
  dsimp [head,step,u,w]
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [Int.natCast_sub hu,Int.natCast_sub hdm,Int.natCast_sub hw,Int.natCast_sub hv2,
    Int.natCast_sub (show 4≤7*v^2 by omega)]
  dsimp [m,d]
  push_cast [Nat.cast_sub (show j≤14*v by omega),Nat.cast_sub (show j≤7*v by omega),
    Nat.cast_sub hv2]
  have hi : (s:ℤ)^2 + 3 = 7*(v:ℤ)^2 := by exact_mod_cast hs
  exact pencil v s j hi

theorem family (L : ℕ) :
    ∃ v : ℕ, L<v ∧ 0<step v ∧
      ∀ j≤v, SumOfRPowerful 3 (head v+step v*j) := by
  obtain ⟨v,s,hv,h⟩ := arbitrarily_large L
  have hp : 0<v := by omega
  have hv2 := Nat.one_le_pow 2 v hp
  refine ⟨v,hv,?_,fun j hj => progress v s j hp h hj⟩
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hp)) (by omega)

#print axioms pell
#print axioms arbitrarily_large
#print axioms pencil
#print axioms progress
#print axioms family
end Erdos1107.ShortStep

