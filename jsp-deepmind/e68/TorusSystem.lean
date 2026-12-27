import SailFree
import SlideEGF
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail
noncomputable section
set_option maxHeartbeats 1750000

def term (n a j t : ℕ) : ℚ :=
  if a*n < n+t+j then (n.factorial:ℚ) * atom a j (n+t) else 0
def G (n a j : ℕ) : Series := PowerSeries.mk (term n a j)
def P (n b : ℕ) : Series := z^(b*n) * kC (((n.factorial:ℚ)^b)⁻¹)

theorem at_G (n a j t : ℕ) : cf t (G n a j) = term n a j t := PowerSeries.coeff_mk _ _
theorem at_P (n b t : ℕ) : cf t (P n b) =
    if t=b*n then ((n.factorial:ℚ)^b)⁻¹ else 0 := by
  rw [P,mul_comm,cf,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split <;> simp
theorem P_zero (n : ℕ) : P n 0=1 := by simp [P,kC]

theorem dP (n b : ℕ) : δ (P n b)=kC (b*n:ℕ)*P n b := by
  apply PowerSeries.ext;intro i
  rw [at_δ,PowerSeries.coeff_C_mul,show PowerSeries.coeff i (P n b)=_ from at_P n b i]
  split <;> simp [*]

variable {a j : ℕ}
theorem G_zero (n : ℕ) (hj : j<a) : cf 0 (G n a j) = 0 := by
  rw [at_G,term]
  split
  · rename_i h
    rw [atom,ite_eq_right,mul_zero]
    rintro ⟨m,hm⟩
    have hm' : n+1 ≤ m := by
      by_contra! hn
      have := Nat.mul_le_mul_left a (by omega : m≤n)
      omega
    have ht := Nat.mul_le_mul_left a hm'
    rw [Nat.mul_add,Nat.mul_one] at ht
    have hl := Nat.le_mul_of_pos_left n (by omega : 0<a)
    omega
  · rfl

theorem term_next (n a j t : ℕ) :
    ((n:ℚ)+t+1+j)*term n a j (t+1)=a*term n a (j+1) t := by
  rw [term,term,←Nat.add_assoc,show n+t+1+j=n+t+(j+1) by omega]
  split
  · have ht := atom_step a j (n+t)
    rw [Nat.cast_add] at ht
    linear_combination (n.factorial:ℚ)*ht
  · ring

theorem term_wrap (n t : ℕ) (ha : 0<a) :
    ((n:ℚ)+t+1+↑(a-1))*term n a (a-1) (t+1) =
      a*(term n a 0 t + cf t (P n (a-1))) := by
  have h := atom_wrap ha (n+t)
  rw [Nat.cast_add] at h
  have hm : (a-1)*n+n = a*n := by rw [←Nat.succ_mul,show (a-1).succ=a by omega]
  rw [term,term,←Nat.add_assoc,at_P]
  by_cases he : a*n<n+t
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    linear_combination (n.factorial:ℚ)*h
  by_cases hx : a*n=n+t
  · have hh : (n.factorial:ℚ)*atom a 0 (n+t) = ((n.factorial:ℚ)^(a-1))⁻¹ := by
      rw [atom_plain ha (m:=n) (by omega),pow_zero,
        show (n.factorial:ℚ)^a = (n.factorial:ℚ)^(a-1)*n.factorial by
          rw [←pow_succ,Nat.sub_add_cancel ha]]
      field_simp
    rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega),←hh]
    linear_combination (n.factorial:ℚ)*h
  by_cases hg : a*n<n+t+1+(a-1)
  · rw [ite_eq_left hg,ite_eq_right (by omega),ite_eq_right (by omega)]
    have hz : atom a 0 (n+t)=0 := by
      rw [atom,ite_eq_right]
      rintro ⟨m,hm⟩
      have hn : m<n := by
        by_contra! hh
        have := Nat.mul_le_mul_left a hh
        omega
      have ht := Nat.mul_le_mul_left a hn
      rw [Nat.mul_succ] at ht
      omega
    rw [hz] at h
    linear_combination (n.factorial:ℚ)*h
  · rw [ite_eq_right hg,ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem dG_step (n : ℕ) (hj : j+1<a) :
    δ (G n a j) = kC a * (z * G n a (j+1)) - kC ((n:ℚ)+j) * G n a j := by
  apply PowerSeries.ext;intro t
  rw [at_δ,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
  cases t with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul,show PowerSeries.coeff 0 (G n a j)=0 from
      G_zero n (by omega)]
    ring
  | succ i =>
    rw [PowerSeries.coeff_succ_X_mul,Nat.cast_succ]
    change ((i:ℚ)+1)*cf (i+1) (G n a j)= (a:ℚ)*cf i (G n a (j+1))-
      ((n:ℚ)+j)*cf (i+1) (G n a j)
    rw [at_G,at_G]
    linear_combination term_next n a j i

theorem dG_last (n : ℕ) (ha : 0<a) :
    δ (G n a (a-1)) = kC a * (z * (G n a 0 + P n (a-1))) -
      kC ((n:ℚ)+↑(a-1)) * G n a (a-1) := by
  apply PowerSeries.ext;intro t
  rw [at_δ,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
  cases t with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul,show PowerSeries.coeff 0 (G n a (a-1))=0 from
      G_zero n (by omega)]
    ring
  | succ i =>
    rw [PowerSeries.coeff_succ_X_mul,map_add,Nat.cast_succ]
    change ((i:ℚ)+1)*cf (i+1) (G n a (a-1))= (a:ℚ)*(cf i (G n a 0)+cf i (P n (a-1)))-
      ((n:ℚ)+↑(a-1))*cf (i+1) (G n a (a-1))
    rw [at_G,at_G]
    linear_combination term_wrap n i ha

end
#print axioms dP
#print axioms dG_step
#print axioms dG_last
end E68.Torus
