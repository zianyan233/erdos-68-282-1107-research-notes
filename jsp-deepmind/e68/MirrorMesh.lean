import TransSharp
namespace E68.Mirror
open E68.Differences E68.Transfer
noncomputable section
set_option maxHeartbeats 1250000

theorem avoid (h : ℕ) (y : ℝ) (hh1 : 1 ≤ h) :
    ∃ l, h ≤ l ∧ l ≤ h+1 ∧ u 0 h l * y ≠ (v 0 h l:ℝ) := by
  by_cases hh : u 0 h h * y ≠ (v 0 h h:ℝ)
  · exact ⟨h,le_rfl,by omega,hh⟩
  replace hh := not_ne_iff.mp hh
  refine ⟨h+1,by omega,le_rfl,?_⟩
  intro hj
  have ha := shifted (h:=h) le_rfl 0
  have hb := shifted (h:=h) (Nat.le_succ _) 0
  rw [←hh,←mul_sub] at ha
  rw [←hj,←mul_sub,pow_succ] at hb
  have hz : (-1:ℝ)^h * ((u 0 h (h+1):ℝ) * Δ h (r 1) (0+h) +
      (u 0 h h:ℝ) * Δ (h+1) (r 1) (0+h)) = 0 := by
    linear_combination -(u 0 h (h+1):ℝ)*ha + (u 0 h h:ℝ)*hb
  have hp : 0 < u 0 h (h+1) := by
    have he : 0 < E68.Transfer.P (0+h) (h+1) := by
      exact (pair_basic (by omega : 1 ≤ 0+h) (h+1)).1
    simpa [u] using he
  have hp' : 0 < Δ h (r 1) (0+h) := r_posdif (by decide) h _
  have hm : 0 < Δ (h+1) (r 1) (0+h) := r_posdif (by decide) (h+1) _
  exact (mul_ne_zero (by simp) (by positivity)) hz

theorem linear_mesh {D h l : ℕ} {y : ℝ} (hd : 0 < D)
    (hi : ∃ z : ℤ, (D:ℝ)*y = z) (hh : 4*D ≤ h.factorial)
    (hl : h ≤ l) (hne : u 0 h l*y ≠ (v 0 h l:ℝ)) :
    1 ≤ 2*(D:ℝ)*u 0 h l*|y-r 1 0| := by
  obtain ⟨z,hz⟩ := hi
  have hai : (D:ℝ)*(u 0 h l*y-v 0 h l) = (↑((u 0 h l:ℤ)*z-D*(v 0 h l:ℤ)):ℝ) := by
    push_cast;rw [←hz];ring
  have hn : (D:ℝ)*(u 0 h l*y-v 0 h l) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
  rw [hai] at hn
  have hn' : (u 0 h l:ℤ)*z-D*(v 0 h l:ℤ) ≠ 0 := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ |(D:ℝ)*(u 0 h l*y-v 0 h l)| := by
    rw [hai]
    have hp := abs_pos.mpr hn'
    exact_mod_cast (show (1:ℤ) ≤ |(u 0 h l:ℤ)*z-D*(v 0 h l:ℤ)| from hp)
  have hf : h.factorial*|u 0 h l*r 1 0-v 0 h l| ≤ (2:ℝ) := by
    have hp : 0 < Δ l (r 1) (0+h) := r_posdif (by decide) l _
    rw [←abs_of_pos (by positivity : 0 < (h.factorial:ℝ)),←abs_mul,shifted hl,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hp]
    exact δ_two _ _
  have hd' : 4*(D:ℝ) ≤ h.factorial := by exact_mod_cast hh
  have hs := (mul_le_mul_of_nonneg_right hd' (abs_nonneg _)).trans hf
  rw [abs_mul,abs_of_pos (by positivity : 0 < (D:ℝ)),
    show u 0 h l*y-(v 0 h l:ℝ) = u 0 h l*(y-r 1 0)+(u 0 h l*r 1 0-v 0 h l) by ring] at h1
  have hw := h1.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hw
  linarith

theorem e_mesh {D h : ℕ} {y : ℝ} (hd : 0 < D) (hi : ∃ z : ℤ, (D:ℝ)*y = z)
    (hh : 4*D ≤ h.factorial) :
    1 ≤ 2*(D:ℝ)*(2*h+1:ℝ)*4^h*h.factorial*|y-r 1 0| := by
  have hp : 1 ≤ h := by
    by_contra hx
    have : h=0 := by omega
    subst h; norm_num at hh; omega
  obtain ⟨l,hl,hl',hne⟩ := avoid h y hp
  have hs := linear_mesh hd hi hh hl hne
  have hc : u 0 h l ≤ (2*h+1)*4^h*h.factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos h)
    have ha := uCost 0 h l
    rw [Nat.factorial_zero,one_mul] at ha
    apply le_trans ha
    apply le_trans (Nat.factorial_le (by omega : 0+h+l ≤ h+h+1))
    rw [Nat.factorial_succ,two_mul]
    apply le_trans (Nat.mul_le_mul_left (h+h+1) (E68.Transfer.double h))
    exact le_of_eq (by ring)
  have hc' : (u 0 h l:ℝ) ≤ (2*h+1:ℝ)*4^h*h.factorial := by exact_mod_cast hc
  rw [mul_assoc (2*(D:ℝ)*(2*h+1:ℝ)),mul_assoc (2*(D:ℝ)),←mul_assoc (2*h+1:ℝ)]
  exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by positivity))
    (abs_nonneg _))

#print axioms avoid
#print axioms linear_mesh
#print axioms e_mesh
end
end E68.Mirror
