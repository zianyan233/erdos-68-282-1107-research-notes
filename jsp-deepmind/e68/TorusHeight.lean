import TorusSystem
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail E68.Slide Chebyshev
noncomputable section
set_option maxHeartbeats 1200000

def bound (n a t : ℕ) (f : Series) := ∃ g : ℕ, g ≤ a^(n+t) ∧
    ((n+t).choose t:ℚ) * ((t.factorial:ℚ)*cf t f) = g
theorem G_bound (n : ℕ) {a j : ℕ} (hj : j<a) (t : ℕ) :
    bound n a t (G n a j) := by
  unfold bound
  rw [at_G,term]
  split
  · obtain ⟨g,hg,h⟩ := atom_int hj (n+t)
    refine ⟨g,hg,?_⟩
    have he : ((n+t).choose t:ℚ)*t.factorial*n.factorial = (n+t).factorial := by
      exact_mod_cast (show (n+t).choose t*t.factorial*n.factorial=(n+t).factorial by
        rw [mul_right_comm,Nat.add_choose_mul_factorial_mul_factorial])
    rw [←h,←he];ring
  · exact ⟨0,by omega,by simp⟩

theorem P_bound (n b t : ℕ) : bound n (b+1) t (P n b) := by
  unfold bound
  rw [at_P]
  split
  · rename_i ht
    subst t
    obtain ⟨g,hg,h⟩ := atom_int (show 0<b+1 by omega) (n+b*n)
    rw [atom_plain (m:=n) (by omega) (by rw [Nat.succ_mul];omega),pow_zero,pow_succ] at h
    have he : ((n+b*n).choose (b*n):ℚ)*(b*n).factorial*n.factorial = (n+b*n).factorial := by
      exact_mod_cast (show (n+b*n).choose (b*n)*(b*n).factorial*n.factorial=
        (n+b*n).factorial by rw [mul_right_comm,Nat.add_choose_mul_factorial_mul_factorial])
    refine ⟨g,hg,?_⟩
    rw [←h,←he]
    field_simp
  · exact ⟨0,by omega,by simp⟩

theorem bound.clear {n a t : ℕ} {f : Series} (hf : bound n a t f)
    {L : ℕ} (hl : t ≤ L) :
    ∃ g : ℕ, (Nat.lcmUpto (n+L):ℚ)*(t.factorial*cf t f)=g := by
  obtain ⟨c,_,hc⟩ := hf
  have hd := (choose_dvd_lcmUpto (show t ≤ n+t by omega)).trans
    (Nat.lcmUpto_dvd_lcmUpto (Nat.add_le_add_left hl _))
  obtain ⟨z,hz⟩ := hd
  refine ⟨z*c,?_⟩
  rw [hz,Nat.cast_mul,Nat.cast_mul,mul_comm _ (z:ℚ),mul_assoc,hc]

theorem bound.size {n a t : ℕ} {f : Series} (hf : bound n a t f) :
    0 ≤ (t.factorial:ℚ)*cf t f ∧ (t.factorial:ℚ)*cf t f ≤ (a:ℚ)^(n+t) := by
  obtain ⟨c,hc,h⟩ := hf
  have hb : (1:ℚ) ≤ ↑((n+t).choose t) := by
    exact_mod_cast Nat.choose_pos (show t≤n+t by omega)
  have h0 := nonneg_of_mul_nonneg_right (h.ge.trans' (Nat.cast_nonneg c)) (by linarith)
  refine ⟨h0,(le_mul_of_one_le_left h0 hb).trans ?_⟩
  rw [h];exact_mod_cast hc

end
#print axioms G_bound
#print axioms P_bound
#print axioms bound.clear
#print axioms bound.size
end E68.Torus
