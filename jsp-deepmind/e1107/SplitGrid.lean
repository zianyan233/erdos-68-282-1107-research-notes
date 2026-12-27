import SplitUnit
import Raise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! 先固定短乘子 l 的剩余类，再以逆五次幂选择 h。 -/
namespace Erdos1107.Split
open Nat Template

abbrev W : ℕ := 243000000

theorem grid {m M : ℕ} (hm : 0<m) (hM : 0<M) (L c : ℕ) :
    ∃ x : ℕ, x ≡ c [MOD M] ∧ L ≤ m*x ∧ m*x ≤ L+m*M := by
  obtain ⟨b,hb⟩ := mod_compl hM (L/m) c
  obtain ⟨z,hz,hzM,he⟩ := small_rep hM b
  refine ⟨L/m+z,(he.add_left _).trans hb,?_,?_⟩
  · rw [Nat.mul_add]
    have h := Nat.mod_add_div L m
    have := Nat.mod_lt L hm
    have := Nat.le_mul_of_pos_right m hz
    omega
  · rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_div_le L m) (Nat.mul_le_mul_left _ hzM)

theorem grid_unit {p m M : ℕ} (hp : p.Prime) (hm : 0<m)
    (hM : 0<M) (hc : M.Coprime p) (L c : ℕ) :
    ∃ x : ℕ, x ≡ c [MOD M] ∧ L ≤ m*x ∧ m*x ≤ L+2*(m*M) ∧ x.Coprime p := by
  obtain ⟨x,hx,hlo,hhi⟩ := grid hm hM L c
  by_cases h : p ∣ x
  · have h' : x+M ≡ c [MOD M] := by simpa using hx.add (modEq_zero_iff_dvd.mpr (dvd_refl M))
    refine ⟨x+M,h',by rw [mul_add];omega,by rw [mul_add];omega,?_⟩
    apply Coprime.symm
    exact hp.coprime_iff_not_dvd.mpr fun e =>
      hp.coprime_iff_not_dvd.mp hc.symm ((Nat.dvd_add_right h).mp e)
  exact ⟨x,hx,hlo,by omega,(hp.coprime_iff_not_dvd.mpr h).symm⟩

lemma PrimeChoice.cop {p : ℕ} (hp : PrimeChoice p) : (30:ℕ).Coprime p := by
  have c (x : ℕ) (h : 0<x) (h5 : x≤5) : x.Coprime p :=
    (hp.prime.coprime_iff_not_dvd.mpr (fun e =>
      (Nat.not_le_of_lt (lt_of_le_of_lt h5 hp.large)) (Nat.le_of_dvd h e))).symm
  exact ((c 2 (by decide) (by decide)).mul_left (c 3 (by decide) (by decide))).mul_left
    (c 5 (by decide) (by decide))

structure Grid (A R H u d l h : ℕ) : Prop where
  lower : 1300000000*R*H*d^11 ≤ A*l*u^2
  upper : A*l*u^2 ≤ 1300010000*R*H*d^11
  small : 1000000*R*d^5 ≤ h
  large : h ≤ 1001000*R*d^5
  left : A*l*u^2 ≡ 980*H*d^6 [MOD 720]
  right : W*l ≡ u [MOD R]
  one : h ≡ 1 [MOD 720*R]
  branch : ∀ t, u = t + W*l*h^5 → d^5 ∣ u^2+u*t+t^2

theorem build_grid {A R H u p d : ℕ} (hp : PrimeChoice p) (hd : ∃ a : ℕ, d=p^a)
    (hc : (A*u*R).Coprime 30) (hpR : (u*R).Coprime p)
    (hA : 0<A) (hu : 0<u) (hR : 0<R) (h0 : A*u^2 ≤ H*d^11) :
    ∃ l h, Grid A R H u d l h := by
  have ha := hc.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right A u) R)
  have hr := hc.of_dvd_left (dvd_mul_left R _)
  have huu := hc.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left u A) R)
  have hv : (A*u^2).Coprime 720 :=
    ((ha.mul_left (huu.pow_left 2)).pow_right 4).of_dvd_right (by decide)
  have hj : (720:ℕ).Coprime R := ((hr.symm.pow_left 4).of_dvd_left (by decide))
  have hw : W.Coprime R := (hr.symm.pow_left 6).of_dvd_left (by decide)
  have hpr := hpR.of_dvd_left (dvd_mul_left R u)
  have hpu := hpR.of_dvd_left (dvd_mul_right u R)
  have hpc : (720*R).Coprime p :=
    ((hp.cop.pow_left 4).of_dvd_left (by decide)).mul_left hpr
  obtain ⟨i,hi⟩ := solve_linear hv (980*H*d^6)
  obtain ⟨j,hj'⟩ := solve_linear hw u
  obtain ⟨c,ci,cj⟩ := chineseRemainder hj i j
  obtain ⟨l,lc,lo,up,lp⟩ := grid_unit hp.prime (by positivity : 0<A*u^2)
    (by positivity) hpc (1300000000*R*H*d^11) c
  have lh : A*l*u^2 ≡ 980*H*d^6 [MOD 720] := by
    rw [mul_right_comm]
    exact ((((lc.of_dvd (dvd_mul_right _ _)).trans ci).mul_left _).trans hi)
  have lr : W*l ≡ u [MOD R] :=
    (((lc.of_dvd (dvd_mul_left _ _)).trans cj).mul_left W).trans hj'
  have lw : (W*l).Coprime p :=
    ((hp.cop.pow_left 6).of_dvd_left (by decide)).mul_left lp
  obtain ⟨a,ha'⟩ := hd
  have hd' : 0<d := by rw [ha']; exact Nat.pow_pos hp.prime.pos
  have ht : d^5=p^(a*5) := by rw [ha',pow_mul]
  obtain ⟨y,hy⟩ := twist (n:=a*5) hp hpu lw
  rw [← ht] at hy
  have he : (720*R).Coprime (d^5) := by rw [ht]; exact hpc.pow_right _
  obtain ⟨z,za,zb⟩ := chineseRemainder he 1 y
  obtain ⟨h,hz,hs,hl⟩ := grid (by decide : 0<1) (by positivity : 0<720*R*d^5)
    (1000000*R*d^5) z
  rw [one_mul] at hs
  rw [one_mul,one_mul] at hl
  refine ⟨l,h,?_,?_,hs,?_,lh,lr,(hz.of_dvd (dvd_mul_right _ _)).trans za,?_⟩
  · rwa [mul_right_comm A]
  · have h1 := Nat.mul_le_mul_left R h0
    nlinarith only [up,h1,Nat.zero_le (R*H*d^11)]
  · nlinarith only [hl,Nat.zero_le (R*d^5)]
  exact fun t => hy h t ((hz.of_dvd (dvd_mul_left _ _)).trans zb)

#print axioms grid_unit
#print axioms PrimeChoice.cop
#print axioms build_grid
end Erdos1107.Split
