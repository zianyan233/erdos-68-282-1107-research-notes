import PositiveSurface
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! 两个双费用根的临界情形：一个二次式的高次幂不能由纯偶次幂和抵消。 -/
namespace Erdos1107.Ray
open Finset
variable {I : Type*} [Fintype I]

def Mid (f : ℝ → ℝ) := ∀ x y : ℝ, 2 * f ((x+y)/2) ≤ f x+f y

theorem evenMid {r : ℕ} (hr : 2 ≤ r) (he : Even r) {c : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (a b : I → ℝ) :
    Mid (fun x => ∑ i, c i * (a i*x + b i)^r) := by
  intro x y
  dsimp only
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h (u v : ℝ) : 2*((u+v)/2)^r ≤ u^r+v^r := by
    have hh : (0:ℝ)<1/2 := by norm_num
    have h2 : (1:ℝ)/2+1/2=1 := by norm_num
    have e := (strictConvexOn_pow hr).convexOn.2
      (show |u| ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (abs_nonneg u))
      (show |v| ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (abs_nonneg v)) hh.le hh.le h2
    simp only [smul_eq_mul,he.pow_abs] at e
    have hp : |(u+v)/2| ≤ 1/2*|u|+1/2*|v| := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_add_le u v]
    have t := (pow_le_pow_left₀ (abs_nonneg _) hp r).trans e
    rw [he.pow_abs] at t
    linarith
  rw [show a i*((x+y)/2)+b i=((a i*x+b i)+(a i*y+b i))/2 by ring]
  linarith only [mul_le_mul_of_nonneg_left (h (a i*x+b i) (a i*y+b i)) (hc i)]

private theorem ratio (k : ℕ) (hk : 2≤k) :
    2*((7:ℝ)/16)^k < (3/4:ℝ)^k := by
  have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (7:ℝ)/12)
    (by norm_num : (7:ℝ)/12 ≤ 1) hk
  have hh : 2*((7:ℝ)/12)^k<1 := by linarith
  rw [show (7:ℝ)/16=7/12*(3/4) by norm_num,mul_pow,← mul_assoc]
  exact (mul_lt_mul_of_pos_right hh (by positivity : (0:ℝ)<(3/4:ℝ)^k)).trans_eq (one_mul _)

theorem quadratic {g : ℝ → ℝ} (hg : Mid g) {k : ℕ} (hk : 2 ≤ k)
    {B C m z : ℝ} (hz : 0 < C*(z^2+B)^k)
    (eq : ∀ x : ℝ, g x+C*(x^2+B)^k=m) : False := by
  have h (x y : ℝ) : C*(x^2+B)^k+C*(y^2+B)^k ≤
      2*(C*(((x+y)/2)^2+B)^k) := by
    linarith only [hg x y,eq x,eq y,eq ((x+y)/2)]
  rcases lt_trichotomy 0 C with cp|cz|cn
  · let t := Real.sqrt (2*|B|+1)
    have ht : t^2=2*|B|+1 := Real.sq_sqrt (by positivity)
    have hu := h (-t) t
    rw [neg_sq,neg_add_cancel,zero_div,zero_pow (by decide : 2≠0),zero_add] at hu
    have hp : |B| < t^2+B := by linarith [neg_le_abs B]
    have hv := pow_lt_pow_left₀ hp (abs_nonneg B) (by omega : k≠0)
    rw [← abs_pow] at hv
    linarith only [hu,mul_lt_mul_of_pos_left ((le_abs_self (B^k)).trans_lt hv) cp]
  · simp [← cz] at hz
  have hz' : (z^2+B)^k < 0 := by
    by_contra! hh
    exact hz.not_ge (mul_nonpos_of_nonpos_of_nonneg cn.le hh)
  have hb : B < 0 := by
    by_contra! hb'
    exact hz'.not_ge (pow_nonneg (add_nonneg (sq_nonneg _) hb') k)
  have ho : Odd k := by
    rcases Nat.even_or_odd k with he|he
    · exact False.elim (hz'.not_ge (he.pow_nonneg _))
    · exact he
  have hb' : B^k < 0 := by
    have ht := ho.strictMono_pow hb
    simpa [show k≠0 by omega] using ht
  have ht : 0<C*B^k := mul_pos_of_neg_of_neg cn hb'
  let t := Real.sqrt (-B)
  have hsq : t^2 = -B := Real.sq_sqrt (by linarith)
  have h1 : (t/2)^2+B = B*(3/4) := by linarith
  have h2 : ((t+t/2)/2)^2+B=B*(7/16) := by linarith
  have he := h t (t/2)
  rw [h1,h2,hsq,neg_add_cancel,zero_pow (by omega : k≠0),mul_zero,zero_add,
    mul_pow,mul_pow] at he
  linarith only [he,mul_lt_mul_of_pos_left (ratio k hk) ht]

theorem noPair {r k : ℕ} (hr : 2 ≤ r) (he : Even r) (hk : 2 ≤ k)
    {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) (a b : I → ℝ) {B C m z : ℝ}
    (hz : 0 < C*(z^2+B)^k)
    (eq : ∀ x : ℝ, (∑ i, c i * (a i*x + b i)^r)+C*(x^2+B)^k=m) : False :=
  quadratic (evenMid hr he hc a b) hk hz eq

#print axioms evenMid
#print axioms quadratic
#print axioms noPair
end Erdos1107.Ray
