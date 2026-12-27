import TangentOrder
import Mathlib.Data.Rat.Cast.Lemmas

/-! 有理数上，只要三个坐标均非零，切线第三交点迭代三次不可能返回。 -/
namespace Erdos1107.Moving

theorem Jrat {x y : ℚ} (hy : y ≠ 0) (h : J x y=0) : x+y=0 := by
  let t := x/y
  let s := (t.den:ℚ)/y
  have hd : (t.den:ℚ)≠0 := by exact_mod_cast t.den_nz
  have hs : s≠0 := div_ne_zero hd hy
  have hx : x*s=t.num := by
    rw [← t.mul_den_eq_num]
    dsimp [s,t]
    ring
  have hv : y*s=((t.den:ℤ):ℚ) := by
    rw [Int.cast_natCast]
    exact mul_div_cancel₀ _ hy
  have he := homogeneous x y s
  rw [h,zero_mul,hx,hv] at he
  have hc : J t.num (t.den:ℤ)=0 := by
    unfold J at *
    dsimp [A,B] at he ⊢
    exact_mod_cast he
  have hk := three_return (by simpa using t.reduced : t.num.natAbs.Coprime (t.den:ℤ).natAbs) hc
  have ht : (t.num:ℚ)+((t.den:ℤ):ℚ)=0 := by exact_mod_cast hk
  rw [← hx,← hv,← add_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_right hs

def turn (m : ℚ) (v : ℚ × ℚ) :=
  (-v.1*(v.1^3+2*(m*v.2^3)),v.2*(2*v.1^3+m*v.2^3))

lemma turnA (m : ℚ) (v : ℚ × ℚ) :
    (turn m v).1^3 = A (v.1^3) (m*v.2^3) := by
  dsimp [turn,A]
  ring

lemma turnB (m : ℚ) (v : ℚ × ℚ) :
    m*(turn m v).2^3 = B (v.1^3) (m*v.2^3) := by
  dsimp [turn,B]
  ring

lemma turnX (m : ℚ) (v : ℚ × ℚ) :
    (turn m v).1 = -v.1*(v.1^3+2*(m*v.2^3)) := rfl
lemma turnZ (m : ℚ) (v : ℚ × ℚ) :
    (turn m v).2 = v.2*(2*v.1^3+m*v.2^3) := rfl

theorem third (m : ℚ) (v : ℚ × ℚ) :
    (turn m (turn m (turn m v))).1*v.2-v.1*(turn m (turn m (turn m v))).2 =
      -(v.1*v.2)*J (v.1^3) (m*v.2^3) := by
  rw [turnX m (turn m (turn m v)),turnZ m (turn m (turn m v)),
    turnA m (turn m v),turnB m (turn m v),turnX m (turn m v),turnZ m (turn m v),
    turnA m v,turnB m v,turnX m v,turnZ m v]
  unfold J
  ring

theorem no_return (m : ℚ) (v : ℚ × ℚ)
    (hm : m≠0) (hx : v.1≠0) (hz : v.2≠0) (hy : v.1^3+m*v.2^3≠0) :
    (turn m (turn m (turn m v))).1*v.2 ≠ v.1*(turn m (turn m (turn m v))).2 := by
  intro he
  have h := third m v
  rw [he,sub_self] at h
  exact hy (Jrat (mul_ne_zero hm (pow_ne_zero 3 hz))
    ((mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero hx hz))))

#print axioms Jrat
#print axioms third
#print axioms no_return
end Erdos1107.Moving
