import Mathlib.Data.ZMod.Basic
import SixContact

/-! 在任意一个有限模环记录有理数的值；不需要选择标准分数形式。 -/
namespace Erdos1107.Contact

variable {n : ℕ}

def Red (n : ℕ) (z : ℚ) (w : ZMod n) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ IsUnit (b : ZMod n) ∧ z*b=a ∧ (a : ZMod n)=w*b

namespace Red

variable {z t : ℚ} {v w : ZMod n}

lemma integer (a : ℤ) : Red n a a :=
  ⟨a,1,one_ne_zero,by simp,by simp,by simp⟩

lemma nat (a : ℕ) : Red n a a := by simpa using integer (n:=n) a
lemma one : Red n 1 1 := by simpa using nat (n:=n) 1
lemma lit2 : Red n 2 2 := by simpa using nat (n:=n) 2
lemma lit3 : Red n 3 3 := by simpa using nat (n:=n) 3
lemma lit5 : Red n 5 5 := by simpa using nat (n:=n) 5
lemma lit6 : Red n 6 6 := by simpa using nat (n:=n) 6

lemma neg (h : Red n z w) : Red n (-z) (-w) := by
  obtain ⟨a,b,hb,hu,he,hw⟩ := h
  exact ⟨-a,b,hb,hu,by rw [neg_mul,he,Int.cast_neg],by rw [Int.cast_neg,hw,neg_mul]⟩

lemma add (h : Red n z w) (i : Red n t v) : Red n (z+t) (w+v) := by
  obtain ⟨a,b,hb,hu,he,hw⟩ := h
  obtain ⟨c,d,hd,hv,hf,hv'⟩ := i
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,by rw [Int.cast_mul];exact hu.mul hv,?_,?_⟩
  · push_cast
    rw [← he,← hf]
    ring
  · push_cast
    rw [hw,hv']
    ring

lemma sub (h : Red n z w) (i : Red n t v) : Red n (z-t) (w-v) := by
  simpa only [sub_eq_add_neg] using h.add i.neg

lemma mul (h : Red n z w) (i : Red n t v) : Red n (z*t) (w*v) := by
  obtain ⟨a,b,hb,hu,he,hw⟩ := h
  obtain ⟨c,d,hd,hv,hf,hv'⟩ := i
  refine ⟨a*c,b*d,mul_ne_zero hb hd,by rw [Int.cast_mul];exact hu.mul hv,?_,?_⟩
  · push_cast
    rw [← he,← hf]
    ring
  · push_cast
    rw [hw,hv']
    ring

lemma pow (h : Red n z w) (r : ℕ) : Red n (z^r) (w^r) := by
  obtain ⟨a,b,hb,hu,he,hw⟩ := h
  exact ⟨a^r,b^r,pow_ne_zero r hb,by rw [Int.cast_pow];exact hu.pow _,
    by rw [Int.cast_pow,←mul_pow,he,Int.cast_pow],
    by rw [Int.cast_pow,hw,mul_pow,Int.cast_pow]⟩

lemma inv (h : Red n z w) (hz : z≠0) (hw : IsUnit w) : Red n z⁻¹ w⁻¹ := by
  obtain ⟨a,b,hb,hu,he,ha⟩ := h
  have hq : (a:ℚ)≠0 := he ▸ mul_ne_zero hz (by exact_mod_cast hb : (b:ℚ)≠0)
  refine ⟨b,a,by exact_mod_cast hq,ha.symm ▸ hw.mul hu,?_,?_⟩
  · rw [←he,←mul_assoc,inv_mul_cancel₀ hz,one_mul]
  · rw [ha,←mul_assoc,mul_comm w⁻¹,ZMod.mul_inv_of_unit _ hw,one_mul]

lemma frac (a b : ℕ) (hb : 0<b) (hc : b.Coprime n) :
    Red n ((a:ℚ)/b) (a*(b:ZMod n)⁻¹) := by
  rw [div_eq_mul_inv]
  exact (nat a).mul ((nat b).inv (by positivity) ((ZMod.isUnit_iff_coprime _ _).mpr hc))

lemma unique (h : Red n z w) (i : Red n z v) : w=v := by
  obtain ⟨a,b,hb,hu,he,hw⟩ := h
  obtain ⟨c,d,hd,hv,hf,hv'⟩ := i
  have eq : a*d=c*b := by
    have ee : (a:ℚ)*d=c*(b:ℚ) := by rw [←he,←hf];ring
    exact_mod_cast ee
  apply (hu.mul hv).mul_left_inj.mp
  calc
    _ = ((a*d:ℤ):ZMod n) := by rw [Int.cast_mul,hw];ring
    _ = _ := by rw [eq,Int.cast_mul,hv'];ring

lemma eval {a : ℤ} (h : Red n z w) (he : z = a) : (a:ZMod n)=w :=
  (integer a).unique (he ▸ h)

lemma clear (h : Red n z w) :
    ∃ B : ℕ, 0<B ∧ B.Coprime n ∧ ∃ A : ℤ, z*B=A := by
  obtain ⟨a,b,hb,hu,he,_⟩ := h
  refine ⟨b.natAbs,Int.natAbs_pos.mpr hb,(ZMod.isUnit_iff_coprime _ _).mp ?_,?_⟩
  · rcases Int.natAbs_eq b with ha|ha <;> rw [ha] at hu <;> simpa using hu
  · rcases Int.natAbs_eq b with ha|ha
    · exact ⟨a,by rw [ha] at he; simpa using he⟩
    · refine ⟨-a,?_⟩
      rw [ha,Int.cast_neg,Int.cast_natCast,mul_neg] at he
      rw [Int.cast_neg,←he,neg_neg]

end Red
#print axioms Red.unique
#print axioms Red.clear
#print axioms Red.inv
end Erdos1107.Contact
