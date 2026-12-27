import TransGap

namespace E68.Transfer
open E68.Quad E68.Differences E68.Hyper E68.Stair Finset
set_option maxHeartbeats 1450000

def stripped (n : ℕ) := ((d n:ℚ) * H n).den

theorem strip_eq (n : ℕ) :
    (H n).den = stripped n * Nat.gcd (d n) (H n).den := by
  have h := Rat.den_mul_den_eq_den_mul_gcd (d n:ℚ) (H n)
  rw [Rat.den_natCast,Rat.num_natCast,one_mul,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.gcd_comm (d n * _),mul_comm (d n) (H n).num.natAbs,
    Nat.Coprime.gcd_mul_left_cancel_right _ (H n).reduced,Nat.gcd_comm] at h
  exact h

theorem strip_prev {n : ℕ} (hn : 2 ≤ n) :
    stripped n = ((d n:ℚ) * H (n-1)).den := by
  have he := prefixDiff (n-1) 1 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),block,block,zero_add,term,show n-1+0+1=n by omega] at he
  have hd : (d n:ℚ) ≠ 0 := by exact_mod_cast (dpos hn).ne'
  rw [stripped,show H n = H (n-1) + 1/(d n:ℚ) by linarith [he],mul_add,
    mul_one_div,div_self hd]
  simp

theorem prefix_sum (m : ℕ) : (block 1 m:ℝ) =
    ∑ i ∈ range m, 1 / (((i+2).factorial:ℝ)-1) := by
  induction m with
  | zero => simp [block]
  | succ i ih =>
    rw [block,Rat.cast_add,ih,sum_range_succ,term,d,show 1+i+1=i+2 by omega]
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one]

theorem split {n : ℕ} (hn : 2 ≤ n) :
    c n = (d n:ℝ) * S - (↑((d n:ℚ)*H n):ℝ) := by
  let f := fun i : ℕ => 1 / (((i+2).factorial:ℝ)-1)
  have hs : HasSum f S := originalSummable.hasSum
  have he : resid n 0 = S - ∑ i ∈ range (n-1), f i := by
    rw [res_init]
    apply HasSum.tsum_eq
    apply ((hasSum_nat_add_iff' (n-1)).mpr hs).congr_fun
    intro i
    unfold f
    rw [show i+(n-1)+2=n+(i+1) by omega]
  rw [cTail,he,Rat.cast_mul,Rat.cast_natCast,H,prefix_sum,mul_sub]

theorem clear (q : ℚ) : (q.den:ℝ)*(q:ℝ) = q.num := by
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def];field_simp

theorem c_integer {q : ℚ} (hq : (q:ℝ) = S) {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : ℤ, ((q.den * stripped n:ℕ):ℝ) * c n = u := by
  let v := (d n:ℚ)*H n
  refine ⟨(stripped n:ℤ)*d n*q.num - (q.den:ℤ)*v.num,?_⟩
  rw [split hn,←hq,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,←clear,←clear v]
  dsimp only [v,stripped];push_cast;ring

theorem grid {D a b h : ℕ} {z : ℝ} (hd : 0 < D)
    (hi : ∃ u : ℤ, (D:ℝ)*z = u)
    (hp : 0 < (b:ℝ)-a*z) (hb : 4^h*((b:ℝ)-a*z) ≤ 2*(h:ℝ)+1) :
    4^h ≤ D*(2*h+1) := by
  obtain ⟨u,hu⟩ := hi
  have he : (D:ℝ)*((b:ℝ)-a*z) = (↑((D:ℤ)*b-a*u:ℤ):ℝ) := by
    push_cast;rw [←hu];ring
  have hh := mul_pos (show (0:ℝ) < D by positivity) hp
  rw [he] at hh
  have hu' : (0:ℤ) < (D:ℤ)*b-a*u := by exact_mod_cast hh
  have hw : (1:ℝ) ≤ (D:ℝ)*((b:ℝ)-a*z) := by rw [he];exact_mod_cast (show (1:ℤ) ≤ _ by exact hu')
  have hx : (4:ℝ)^h ≤ D*(2*(h:ℝ)+1) := by
    calc
      _ ≤ (4:ℝ)^h * ((D:ℝ)*((b:ℝ)-a*z)) := le_mul_of_one_le_right (by positivity) hw
      _ ≤ _ := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hb (by positivity)
  exact_mod_cast hx

theorem necessary {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n h : ℕ} (hh : 4 ≤ h) (ho : Odd h) (hc : budget n h) :
    4^h ≤ q.den*stripped n*(2*h+1) := by
  have hn := hc.1
  obtain ⟨hp,hb⟩ := single hh ho hc
  exact grid (Nat.mul_pos q.den_pos (Rat.den_pos _)) (c_integer hq (by omega : 2 ≤ n)) hp hb

#print axioms strip_eq
#print axioms strip_prev
#print axioms necessary
end E68.Transfer
