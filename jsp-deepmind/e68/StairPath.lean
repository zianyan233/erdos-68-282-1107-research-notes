import StairWeight

namespace E68.Stair
open E68.Quad E68.Differences
noncomputable section
set_option maxHeartbeats 1100000

/-- y 是有理寄存器。分母可整体乘以 dᵢ(N+1)!/(i+1)! 清掉。 -/
def node (i u v : ℕ) (y : ℚ) : ℚ :=
  u - (d (i+1):ℚ)/d i * (v-y/((i:ℚ)+2))

/-- i 起点，u=tᵢ，z 为上层 t 的和，h 为上层的长度，y=Yᵢ。 -/
inductive Chain : ℕ → ℕ → ℕ → ℕ → ℚ → Prop where
  | stop (i u : ℕ) : Chain i u 0 0 (u:ℚ)
  | push {i v z h : ℕ} {y : ℚ} (u : ℕ) (rest : Chain (i+1) v z h y)
      (lo : 0 ≤ y) (hi : y ≤ (↑(i+1:ℕ):ℚ)+10) :
      Chain i u (v+z) (h+1) (node i u v y)

theorem debt {i u v z : ℕ} {y : ℚ} (hi : 100 ≤ i) :
    c i * node i u v y - (c i*u - ↑(v+z:ℕ)) =
      c (i+1)*y - (c (i+1)*v - z) + weight (i+1)*y := by
  have he := transfer (by omega : 2 ≤ i)
  unfold node weight
  push_cast
  rw [mul_comm] at he
  rw [mul_sub,← mul_assoc,he,show (i:ℝ)+1+1=i+2 by ring]
  field_simp
  ring

theorem debtCap {i u z h : ℕ} {y : ℚ} (ht : Chain i u z h y) (hi : 100 ≤ i) :
    0 ≤ c i * y - (c i*u-z) ∧ c i * y - (c i*u-z) ≤ 4/(i:ℝ) := by
  induction ht with
  | stop j v =>
    simp only [Rat.cast_natCast,Nat.cast_zero,sub_zero,sub_self]
    exact ⟨le_rfl,by positivity⟩
  | @push i v z h y u ht hlo hhi ih =>
    have hp : 0 ≤ (y:ℝ) := by exact_mod_cast hlo
    have hq : (y:ℝ) ≤ (↑(i+1:ℕ):ℝ)+10 := by exact_mod_cast hhi
    obtain ⟨h1,h2⟩ := w_bound (by omega : 100 ≤ i+1)
    have hx := (mul_le_mul_of_nonneg_left hq h1).trans h2
    obtain ⟨h3,h4⟩ := ih (by omega)
    rw [debt hi]
    refine ⟨add_nonneg h3 (mul_nonneg h1 hp), (add_le_add h4 hx).trans ?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith

theorem child {i u z h : ℕ} {y : ℚ} (ht : Chain i u z h y) (hi : 100 ≤ i)
    (he : 0 ≤ c i*u-z) (he' : c i*u-z < 1+c i) :
    0 ≤ y ∧ y ≤ (i:ℚ)+10 := by
  obtain ⟨hp,hq⟩ := debtCap ht hi
  have h1 : (100:ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i:ℝ)*c i < 1 := cHigh hi
  have h3 := cpos (by omega : 2 ≤ i)
  have h4 := cLow (by omega : 5 ≤ i)
  have hy : 0 ≤ (y:ℝ) :=
    nonneg_of_mul_nonneg_right (by linarith only [hp,he]) h3
  have hb : (y:ℝ) ≤ (i:ℝ)+10 := by
    have h5 : c i < 1/(i:ℝ) := (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    have hm : (1/((i:ℝ)+1))*(i+10) ≥ 1+1/(i:ℝ)+4/i := by
      field_simp
      linarith
    apply le_of_mul_le_mul_left _ h3
    linarith only [hm,hq,he',h5,mul_le_mul_of_nonneg_right h4.le
      (by positivity : 0 ≤ (i:ℝ)+10)]
  exact ⟨by exact_mod_cast hy,by exact_mod_cast hb⟩

def Center (i : ℕ) (y : ℚ) := (i:ℚ) ≤ 10*y ∧ 10*y ≤ 9*i

theorem good {i u z h : ℕ} {y : ℚ} (ht : Chain i u z h y) (hi : 200 ≤ i)
    (he : 1/8 < c i*u-z) (he' : c i*u-z < 7/8) : Center i y := by
  obtain ⟨hp,hq⟩ := debtCap ht (by omega)
  have h1 : (200:ℝ) ≤ i := by exact_mod_cast hi
  have h2 := cHigh (by omega : 100 ≤ i)
  have h3 := cpos (by omega : 2 ≤ i)
  have h4 := cLow (by omega : 5 ≤ i)
  have ha : (i:ℝ) ≤ 10*y := by
    apply le_of_mul_le_mul_left _ h3
    linarith only [hp,he,h2]
  have hb : (10:ℝ)*y ≤ 9*i := by
    have hm : 10*(7/8+4/(i:ℝ)) ≤ 1/((i:ℝ)+1)*(9*i) := by
      field_simp
      nlinarith [mul_nonneg (by linarith : 0 ≤ (i:ℝ)-200)
        (by positivity : 0 ≤ (i:ℝ)+1)]
    apply le_of_mul_le_mul_left _ h3
    linarith only [hm,hq,he',mul_le_mul_of_nonneg_right h4.le
      (by positivity : 0 ≤ (9:ℝ)*i)]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem sound {i u z h : ℕ} {y : ℚ} (ht : Chain i u z h y) (hi : 200 ≤ i)
    (hy : Center i y) : 0 < c i*u-z ∧ c i*u-z < 1 := by
  obtain ⟨hp,hq⟩ := debtCap ht (by omega)
  have h1 : (200:ℝ) ≤ i := by exact_mod_cast hi
  have h2 := cHigh (by omega : 100 ≤ i)
  have h3 := cpos (by omega : 2 ≤ i)
  have h4 := cLow (by omega : 5 ≤ i)
  have ha : (i:ℝ) ≤ 10*y := by exact_mod_cast hy.1
  have hb : (10:ℝ)*y ≤ 9*i := by exact_mod_cast hy.2
  have hm : 10*(4/(i:ℝ)) < 1/((i:ℝ)+1)*i := by
    field_simp
    nlinarith
  constructor
  · linarith only [hq,hm,mul_le_mul_of_nonneg_left ha h3.le,
      mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg (α:=ℝ) i)]
  · linarith only [hp,h2,mul_le_mul_of_nonneg_left hb h3.le]

end
#print axioms debtCap
#print axioms child
#print axioms good
#print axioms sound
end E68.Stair
