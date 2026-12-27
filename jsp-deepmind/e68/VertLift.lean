import VertForm
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1300000

abbrev Row := ℕ → ℤ
def re (B : Row) (i : ℕ) : ℝ := B i
def raise (B : Row) : Row
 | 0 => 0
 | i+1 => B i
def J (U : ℤ) (c B : Row) : Row := fun i => c i + U*B i
def V (U : ℤ) (c B : Row) (y : ℝ) (i : ℕ) : ℝ :=
  re (J U c B) i + y * re (raise B) i
def obj (b : ℕ) (f g : Ser) (U : ℤ) (c B : Row) :=
  put b (re c) f + (C (U:ℝ)+g)*put b (re B) f
def rem (f g : Ser) (y : ℝ) := g-C y*f

variable {b : ℕ} {B : Row}

theorem moved (hB : B b = 0) (f : Ser) :
    put b (re (raise B)) f = f * put b (re B) f := by
  unfold put
  rw [sum_range_succ',sum_range_succ (f:=fun i => C (re B i)*f^i)]
  simp only [re,raise,hB,Int.cast_zero,map_zero,zero_mul,add_zero,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem splitObj (hB : B b = 0) (f g : Ser) (U : ℤ) (c : Row) (y : ℝ) :
    obj b f g U c B = put b (V U c B y) f + rem f g y * put b (re B) f := by
  have h : put b (V U c B y) f =
      put b (re c) f + C (U:ℝ) * put b (re B) f + C y*put b (re (raise B)) f := by
    simp only [put,V,re,J,Int.cast_add,Int.cast_mul,map_add,map_mul,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [h,moved hB]
  unfold obj rem;ring

theorem original (b : ℕ) (f g : Ser) (U : ℤ) (c B : Row) (D : ℝ)
    (hg : C D * f = X * (C (U:ℝ) + g)) :
    C D * (f * put b (re B) f) + X * put b (re c) f =
      X * obj b f g U c B := by
  rw [←mul_assoc,hg]
  unfold obj;ring

#print axioms splitObj
#print axioms original
end
end E68.Vert
