import NormDiff

namespace E68.Normalize
open Differences
noncomputable section
set_option maxHeartbeats 900000

def I (k : ℕ) : ℝ := 1+layer k 0
def A (k n : ℕ) : ℤ := (n.factorial:ℤ)^k

theorem base_formula {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (A k n:ℝ)*I k = Y k n + r k n := by
  induction n with
  | zero => simp [I,A,Y,short,fall,r_eq hk]
  | succ n ih =>
    have ha : A k (n+1) = ((n:ℤ)+1)^k * A k n := by
      simp [A,Nat.factorial_succ,mul_pow]
    rw [ha,Y_step,Int.cast_mul,mul_assoc,ih]
    have he : (((n:ℝ)+1)^k)*r k n = 1+r k (n+1) := by
      rw [r_eq hk,layer_step hk,r_eq hk,Nat.factorial_succ,Nat.cast_mul,mul_pow]
      push_cast;field_simp
    push_cast;rw [mul_add,he];ring

theorem D_formula {k : ℕ} (hk : 1 ≤ k) (n d : ℕ) :
    (D d (A k) n:ℝ)*I k = D d (Y k) n + Δ d (r k) n := by
  induction d generalizing n with
  | zero => exact base_formula hk _
  | succ d ih =>
    rw [D,D,Int.cast_sub,Int.cast_sub,sub_mul,ih,ih,Δsucc];ring

theorem A_dvd {k n : ℕ} (d : ℕ) : A k n ∣ D d (A k) n := by
  induction d generalizing n with
  | zero => exact dvd_refl _
  | succ d ih =>
    rw [D]
    exact dvd_sub ih (dvd_trans (show A k n ∣ A k (n+1) by
      unfold A
      exact pow_dvd_pow_of_dvd (by exact_mod_cast Nat.factorial_dvd_factorial (Nat.le_succ n)) k) ih)

theorem norm_full {k n d G : ℕ} (hk : 1 ≤ k) (hG : 0 < G)
    (h1 : G ∣ d.factorial) (h2 : G ∣ n.factorial^k) :
    ∃ B C : ℤ, D d (A k) n = G*B ∧ D d (Y k) n = G*C ∧
    (B:ℝ)*I k - C = Δ d (r k) n/G ∧
    0 < (B:ℝ)*I k - C ∧
    (G:ℝ)*((B:ℝ)*I k - C) ≤ 2*(1/((n:ℝ)+1))^k := by
  obtain ⟨B,hB⟩ := dvd_trans (show (G:ℤ) ∣ A k n by unfold A;exact_mod_cast h2) (A_dvd d)
  obtain ⟨C,hC⟩ := dvd_trans (show (G:ℤ) ∣ d.factorial by exact_mod_cast h1) (Y_dvd hk d n)
  refine ⟨B,C,hB,hC,?_⟩
  have he := D_formula hk n d
  rw [hB,hC] at he;push_cast at he
  have hx : (G:ℝ)*((B:ℝ)*I k-C) = Δ d (r k) n := by linarith
  refine ⟨(eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hx),?_,?_⟩
  · exact pos_of_mul_pos_right (hx.symm ▸ r_posdif hk d n : 0 < (G:ℝ)*((B:ℝ)*I k-C)) (by positivity)
  · rw [hx];simpa using (diff_bound hk d 0 n).2

theorem norm_layer {k n d G m : ℕ} (hk : 1 ≤ k) (hG : 0 < G)
    (h1 : G ∣ d.factorial) (h2 : G*m.factorial^k ∣ n.factorial^k) :
    ∃ B C : ℤ, D d (A k) n = G*B ∧ (B:ℝ)*layer k m - C = Δ d (r k) n/G ∧
      0 < (B:ℝ)*layer k m - C := by
  obtain ⟨B,C,hB,hC,he,hp,_⟩ := norm_full hk hG h1 ((dvd_mul_right _ _).trans h2)
  have hh : (G:ℤ)*A k m ∣ (G:ℤ)*B :=
    hB ▸ dvd_trans (show (G:ℤ)*A k m ∣ A k n by unfold A;exact_mod_cast h2) (A_dvd d)
  obtain ⟨b,hb⟩ := (mul_dvd_mul_iff_left (show (G:ℤ) ≠ 0 by positivity)).mp hh
  refine ⟨B,C-b*Y k m,hB,?_,?_⟩
  all_goals
    have hx : (B:ℝ)*layer k m - (↑(C-b*Y k m:ℤ):ℝ) = (B:ℝ)*I k-C := by
      rw [hb,Int.cast_mul,mul_right_comm _ (b:ℝ) (I k),base_formula hk]
      rw [r_eq hk,A]
      push_cast;ring
  · exact hx.trans he
  · rwa [hx]

end
#print axioms D_formula
#print axioms norm_full
#print axioms norm_layer
end E68.Normalize
