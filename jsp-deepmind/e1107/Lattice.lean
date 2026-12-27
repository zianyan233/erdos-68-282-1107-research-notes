import Kernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
/-! H: 槽位指数的整数关系与留数估值的数值部分。 -/
namespace Erdos1107.Kernel
open Finset

/-- 各行次数相等的补齐所需的二生成元引理。 -/
theorem pad_degree {r n : ℕ} (hr : 0 < r) (hn : r*r ≤ n) :
    ∃ u v : ℕ, n=u*r+v*(r+1) := by
  let v := n%r
  have hv : v<r := Nat.mod_lt n hr
  have h : r ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr hn
  refine ⟨n/r-v, v,?_⟩
  rw [Nat.sub_mul, Nat.mul_add v, Nat.mul_one]
  have h' := Nat.mul_le_mul_right r (hv.le.trans h)
  have h'' : v + n/r*r=n := by rw [Nat.mul_comm (n/r) r]; exact Nat.mod_add_div n r
  omega

def k {r : ℕ} (j : Fin r) : ℤ := (r:ℤ)+j.val

/-- 每行每个独立环面参数的次数。j=0 方程恒真。 -/
def param {r : ℕ} (e : Fin r → ℤ) (z j : Fin r) : ℤ :=
  (r:ℤ)*e j - k j * e z

lemma param_zero {r : ℕ} (hr : 2 ≤ r) (e : Fin r → ℤ)
    (h : ∀ j, param e ⟨0,by omega⟩ j = 0) :
    ∃ l : ℤ, ∀ j, e j = k j*l := by
  let z : Fin r := ⟨0,by omega⟩
  let u : Fin r := ⟨1,by omega⟩
  let l := e u - e z
  have h1 : (r:ℤ)*e u - ((r:ℤ)+1)*e z = 0 := by
    simpa [param,k,u,z] using h u
  have h0 : e z=(r:ℤ)*l := by
    dsimp [l]; linear_combination -h1
  refine ⟨l,fun j => ?_⟩
  have hj : (r:ℤ)*e j - k j*e z = 0 := h j
  rw [h0] at hj
  apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by omega)
  linear_combination hj

def weight {r : ℕ} (d e : Fin r → Fin r → ℤ) : ℤ :=
  ∑ i, ∑ j, d i j * e i j

/-- 变换后各 t 单项式完全相同，当且仅当原指数相差各标量变量的
    整数次幂，且标量指数之和不变。 -/
theorem character_descent {r : ℕ} (hr : 2 ≤ r) {K : ℤ} (hK : K≠0)
    (d : Fin r → Fin r → ℤ) (hd : ∀ i, ∑ j, d i j * k j = K)
    (a b : Fin r → Fin r → ℤ) :
    ((∀ i j, param (a i) ⟨0,by omega⟩ j = param (b i) ⟨0,by omega⟩ j) ∧
     weight d a=weight d b) ↔
    (∃ l : Fin r → ℤ, (∑ i, l i)=0 ∧ ∀ i j, a i j-b i j = k j*l i) := by
  have hw (l : Fin r → ℤ) (hl : ∀ i j, a i j-b i j = k j*l i) :
      weight d a-weight d b=K*∑ i,l i := by
    unfold weight
    rw [←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_sub_distrib,←hd i,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_sub,hl,mul_assoc]
  constructor
  · rintro ⟨hp,hwe⟩
    have hs (i : Fin r) : ∃ u : ℤ, ∀ j, a i j - b i j = k j * u := by
      apply param_zero hr (fun j => a i j-b i j)
      intro j
      unfold param
      have hj := hp i j
      unfold param at hj
      linear_combination hj
    choose l hl using hs
    refine ⟨l,?_,hl⟩
    have h0 := hw l hl
    rw [hwe,sub_self] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hK
  · rintro ⟨l,hz,he⟩
    constructor
    · intro i j
      unfold param
      let z : Fin r := ⟨0, by omega⟩
      have he0 : a i z-b i z=(r:ℤ)*l i := by simpa [k,z] using he i z
      change (r:ℤ)*a i j - k j * a i z = (r:ℤ)*b i j-k j*b i z
      linear_combination (r:ℤ) * he i j - k j * he0
    · apply sub_eq_zero.mp
      rw [hw l he,hz,mul_zero]

/-- 对应射影提升中 r 次典范束与补偿单项式之次数差。 -/
theorem spare_degree {r : ℕ} {K : ℤ} (d : Fin r → Fin r → ℤ)
    (hd : ∀ i, ∑ j, d i j * k j = K) :
    let D := (∑ i, ∑ j, d i j) - 2
    (r:ℤ)*(K-D-1) - (∑ i, ∑ j, d i j*(k j-(r:ℤ))) = (r:ℤ) := by
  dsimp
  simp only [mul_sub,sum_sub_distrib,hd,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← sum_mul]
  ring

/-- 估值检验：含微分外积的一阶损失，所选偏导的单项式阶最小。 -/
theorem order_compensation {r : ℕ} (h m : ℤ) (v : Fin r → Fin r → ℤ)
    (hh : 1≤h) (hm : ∀ i, m ≤ ∑ j, k j * v i j) :
    0 ≤ (r:ℤ)*(h + (∑ i, ∑ j, v i j) - 1 - m) +
      ∑ i, ∑ j, (k j - (r:ℤ)) * v i j := by
  have he : (r:ℤ)*m ≤ ∑ i, ∑ j, k j * v i j := by
    simpa [nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (f:=fun _ : Fin r => m) (fun i _ => hm i))
  have h0 := mul_nonneg (show (0:ℤ) ≤ r by omega) (sub_nonneg.mpr hh)
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [he,h0]

#print axioms pad_degree
#print axioms character_descent
#print axioms spare_degree
#print axioms order_compensation
end Erdos1107.Kernel
