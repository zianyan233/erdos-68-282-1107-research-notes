import TransDen
namespace E68.Arc
noncomputable section
set_option maxHeartbeats 1200000
def size (x : ℚ) : ℝ := max |(x.num:ℝ)| (x.den:ℝ)

theorem weigh (x : ℚ) : x.den * |(x:ℝ)| = |(x.num:ℝ)| := by
  rw [← E68.Transfer.clear,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x.den)]

theorem strip (x : ℚ) (Y : ℕ) :
    x.den = ((Y:ℚ)*x).den * Nat.gcd Y x.den := by
  have h := Rat.den_mul_den_eq_den_mul_gcd (Y:ℚ) x
  rw [Rat.den_natCast,Rat.num_natCast,one_mul,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.gcd_comm (Y * _),mul_comm Y x.num.natAbs,
    Nat.Coprime.gcd_mul_left_cancel_right _ x.reduced,Nat.gcd_comm] at h
  exact h

theorem ratio_den (x : ℚ) (hx : x ≠ 0) : ((x+1)/x).den = x.num.natAbs := by
  rw [add_div,div_self hx,one_div,Rat.ofNat_add_den,Rat.den_inv]
  simp [hx]

theorem ratio (x : ℚ) (hx : x ≠ 0) :
    size ((x+1)/x) = x.den * max |(x:ℝ)+1| |(x:ℝ)| := by
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  have he : (↑((x+1)/x:ℚ).den:ℝ) = x.den * |(x:ℝ)| := by
    rw [ratio_den x hx,weigh]
    simp
  rw [size,←weigh,he,Rat.cast_div,Rat.cast_add,Rat.cast_one,abs_div,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  congr 1
  field_simp

#print axioms strip
#print axioms ratio_den
#print axioms ratio
end
end E68.Arc
