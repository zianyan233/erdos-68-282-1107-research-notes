import CoupledRank
namespace E68.Coupled
open Finset
noncomputable section
set_option maxHeartbeats 1250000

def atom (k l n : ℕ) : ℚ :=
  if k ∣ n+l then (((n+l)/k:ℕ):ℚ)^l / ((((n+l)/k).factorial:ℚ)^k) else 0

def F (k l : ℕ) : Series := PowerSeries.mk (atom k l)

theorem F_at (k l n : ℕ) : PowerSeries.coeff n (F k l) = atom k l n :=
  PowerSeries.coeff_mk _ _

theorem atom_plain {k l n m : ℕ} (hk : 0 < k) (he : n+l = k*m) :
    atom k l n = (m:ℚ)^l/(m.factorial:ℚ)^k := by
  rw [atom,he,ite_eq_left (dvd_mul_right k m),Nat.mul_div_cancel_left _ hk]

theorem atom_base {k l : ℕ} (hl : l < k) : l * atom k l 0 = 0 := by
  by_cases h : l=0
  · simp [h]
  have hh : ¬ k ∣ 0+l := by
    rw [zero_add]
    intro hh
    exact not_le.mpr hl (Nat.le_of_dvd (by omega) hh)
  rw [atom,ite_eq_right hh,mul_zero]

theorem atom_step (k l n : ℕ) :
    ((n:ℚ)+1+l)*atom k l (n+1) = k*atom k (l+1) n := by
  unfold atom
  rw [show n+1+l=n+(l+1) by omega]
  split
  · next h =>
    have he := Nat.mul_div_cancel' h
    have he' : (k:ℚ) * ↑((n+(l+1))/k) = (n:ℚ)+1+l := by
      exact_mod_cast he.trans (by omega : n+(l+1) = n+1+l)
    rw [←he',pow_succ]
    ring
  · simp

theorem atom_wrap {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ((n:ℚ)+1+(k-1:ℕ))*atom k (k-1) (n+1) = k*atom k 0 n := by
  by_cases h : k ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [atom_plain hk (show k*m+1+(k-1) = k*(m+1) by rw [mul_add,mul_one];omega),
      atom_plain hk (show k*m+0=k*m by omega),Nat.factorial_succ,pow_zero]
    have hx : (↑(k*m):ℚ) + 1 + ↑(k-1) = k*((m:ℚ)+1) := by
      rw [Nat.cast_sub hk];push_cast;ring
    rw [hx]
    push_cast
    have hx2 : ((m:ℚ)+1)^k = ((m:ℚ)+1)^(k-1)*((m:ℚ)+1) := by
      rw [←pow_succ,Nat.sub_add_cancel hk]
    rw [mul_pow,hx2]
    field_simp
  · have hh : ¬ k ∣ n+1+(k-1) := by
      rw [show n+1+(k-1)=n+k by omega,Nat.dvd_add_self_right]
      exact h
    simp [atom,h,hh]

#print axioms atom_plain
#print axioms atom_step
#print axioms atom_wrap
end
end E68.Coupled
