import RippleStep
namespace E68.Ripple
open E68.Orbit E68.Differences E68.Quad E68.Stair
noncomputable section
set_option maxHeartbeats 1400000

def phase (n x k : ℕ) := (↑(go n x k % d (n+k):ℕ):ℝ) / (d (n+k):ℝ)

theorem split_one {i : ℕ} (hi : 2 ≤ i) (v : ℕ) :
    (v:ℝ) * ψ i = (v:ℝ)*ψ (i+1) + ↑(v / d i:ℕ) +
      (↑(v % d i:ℕ):ℝ)/(d i:ℝ) := by
  have he : (↑(v % d i:ℕ):ℝ) + d i * ↑(v / d i:ℕ) = v := by
    exact_mod_cast Nat.mod_add_div v (d i)
  have hp := dr hi
  rw [psi_succ hi,ψ]
  field_simp
  linarith

theorem residual {n : ℕ} (hn : 100 ≤ n) (k : ℕ) :
    ((n+k).factorial:ℝ)*freq n (k+1) ≤ 2/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd := dr (by omega : 2 ≤ n+k)
  have hc : (n:ℝ)*c (n+k) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n k)
      (cpos (by omega : 2 ≤ n+k)).le) (cHigh (by omega)).le
  have hh : ((n+k).factorial:ℝ) ≤ 2*d (n+k) := by
    have h1 := dpos (by omega : 2 ≤ n+k)
    have h2 : d (n+k)+1=(n+k).factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
    exact_mod_cast (show (n+k).factorial ≤ 2*d (n+k) by omega)
  rw [freq,← Nat.add_assoc,psi_succ (by omega),← mul_div_assoc,div_le_div_iff₀ hd hp]
  nlinarith only [hh,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (n+k).factorial)]

theorem track {n : ℕ} (hn : 100 ≤ n) (x k : ℕ) :
    Near (phase n x k) (x*freq n 0 - x*freq n (k+1)) (7/(n:ℝ)) := by
  obtain ⟨z,h1,h2⟩ := total hn x k
  have h0 : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : 0 < (↑(n+k:ℕ):ℝ)-1 := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have ha : 4/((n:ℝ)-1) ≤ 5/(n:ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hh := (sub_le_self (4/((n:ℝ)-1)) (show 0 ≤ (4:ℝ)/(↑(n+k:ℕ)-1) by positivity))
  have h4 := h2.trans (hh.trans ha)
  have he := split_one (by omega : 2 ≤ n+k) (go n x k)
  have hb : 0 ≤ (go n x k:ℝ)-x := sub_nonneg.mpr (by exact_mod_cast
    (bounds n x k (by omega)).1)
  have hb' : (go n x k:ℝ)-x ≤ (n+k).factorial := sub_le_iff_le_add'.mpr (by
    exact_mod_cast (bounds n x k (by omega)).2)
  have hu := (mul_le_mul_of_nonneg_right hb' (freq_pos hn (k+1)).le).trans (residual hn k)
  have hl := mul_nonneg hb (freq_pos hn (k+1)).le
  rw [freq,← Nat.add_assoc] at hu hl
  refine ⟨-((z:ℤ)+↑(go n x k / d (n+k):ℕ)),?_⟩
  rw [phase,freq,freq,← Nat.add_assoc,Nat.add_zero,Int.cast_neg,Int.cast_add,
    Int.cast_natCast,Int.cast_natCast,abs_le]
  simp only [div_eq_mul_inv,sub_mul] at h4 hu hl he ⊢
  constructor <;> linarith only [h1,he,h4,hu,hl,show 0 ≤ (n:ℝ)⁻¹ by positivity]

#print axioms track
end
end E68.Ripple
