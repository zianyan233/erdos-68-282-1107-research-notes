import BinCount

/-! 三种输出：整格、模 1 小格、实区间。 -/
namespace E68.Wedge
set_option maxHeartbeats 800000

def count (wrap : Bool) (N W C : ℕ) :=
  if wrap then min N W else C*W/N+1

def data (wrap : Bool) (N x : ℕ) := if wrap then x%N else x
def key (wrap : Bool) (N W x : ℕ) :=
  if wrap && decide (N ≤ W) then x%N else data wrap N x * W / N

theorem key_lt {N W C x : ℕ} (hn : 0<N) (hw : 0<W) (hc : x ≤ C) (w : Bool) :
    key w N W x < count w N W C := by
  cases w
  · simp only [key,data,count,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right _ hc))
  by_cases h : N ≤ W
  · simp [key,count,h,Nat.mod_lt x hn]
  · simp only [key,count,data,h,decide_false,Bool.true_and,Bool.false_eq_true,
      ↓reduceIte,min_eq_right (le_of_not_ge h)]
    apply (Nat.div_lt_iff_lt_mul hn).2
    rw [Nat.mul_comm W]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x hn) hw

def off (w : Bool) (N x : ℕ) := if w then x/N else 0

theorem split (w : Bool) (N x : ℕ) : x = data w N x + N * off w N x := by
  cases w
  · simp [data,off]
  · exact (Nat.mod_add_div x N).symm

theorem near {N W x y : ℕ} (hn : 0<N) (w : Bool) (he : key w N W x = key w N W y) :
    W * |(x:ℤ)-y - (N:ℤ)*((off w N x:ℤ)-off w N y)| < (N:ℤ) := by
  have hx : (x:ℤ) = (data w N x:ℤ)+N*off w N x := by exact_mod_cast split w N x
  have hy : (y:ℤ) = (data w N y:ℤ)+N*off w N y := by exact_mod_cast split w N y
  rw [show (x:ℤ)-y - (N:ℤ)*((off w N x:ℤ)-off w N y) =
      (data w N x:ℤ)-data w N y by linarith only [hx,hy]]
  unfold key at he
  split at he
  · rename_i h
    have hw : w=true := (Bool.and_eq_true _ _).mp h |>.1
    simp [data,hw,he,hn]
  · have hx' := Nat.mod_add_div (data w N x*W) N
    have hy' := Nat.mod_add_div (data w N y*W) N
    have hm := Nat.mod_lt (data w N x*W) hn
    have hm' := Nat.mod_lt (data w N y*W) hn
    rw [he] at hx'
    rw [mul_comm,←abs_of_nonneg (by positivity : (0:ℤ) ≤ W),←abs_mul,sub_mul,abs_lt]
    constructor <;> omega

theorem integer {N W x y : ℕ} (hn : 0<N) (w : Bool)
    (he : key w N W x = key w N W y) (hw : N≤W) :
    (x:ℤ)-y=(N:ℤ)*((off w N x:ℤ)-off w N y) := by
  by_contra h
  have hu := near hn w he
  have hz := Int.one_le_abs (sub_ne_zero.mpr h)
  exact hu.not_ge ((show (N:ℤ) ≤ W by exact_mod_cast hw).trans
    (le_mul_of_one_le_right (by positivity) hz))

#print axioms key_lt
#print axioms near
#print axioms integer
end E68.Wedge
