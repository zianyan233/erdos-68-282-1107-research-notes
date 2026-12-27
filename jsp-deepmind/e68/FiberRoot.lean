import FiberBlock
namespace E68.Fiber
open Finset
noncomputable section
set_option maxHeartbeats 1450000

variable {r s k : ℕ} {ζ : ℂ}
def sieve (ζ : ℂ) (s : ℕ) (P : Exp r → ℤ) :=
  ∑ b ∈ block r s, ζ ^ label b * (P b:ℂ)

def ray (P : Exp r → ℤ) (s : ℕ) (i : Fin r) (k : ℕ) (b : Exp r) : ℤ :=
  ∑ a ∈ block r (s-k), if shift a i k=b then P a else 0

def pf (P : Exp r → ℤ) (s : ℕ) (b : Exp r) : ℤ :=
  ∑ h ∈ range s, ∑ i : Fin r, ray P s i (h+1) b

theorem sieve_sum {α : Type} (ζ : ℂ) (s : ℕ) (u : Finset α) (A : α → Exp r → ℤ) :
    sieve ζ s (fun b => ∑ i ∈ u, A i b) = ∑ i ∈ u, sieve ζ s (A i) := by
  simp only [sieve,Int.cast_sum,mul_sum]
  rw [sum_comm]

theorem single_ray (ζ : ℂ) (P : Exp r → ℤ) (i : Fin r) (hk : k ≤ s) :
    sieve ζ s (ray P s i k) = (ζ^k)^i.val * sieve ζ (s-k) P := by
  simp only [sieve,ray,Int.cast_sum,Int.cast_ite,Int.cast_zero,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hm : shift a i k ∈ block r s := by
    rw [mem,mass_shift,mem.mp ha,Nat.sub_add_cancel hk]
  rw [sum_eq_single_of_mem (shift a i k) hm]
  · rw [ite_eq_left rfl,label_shift,pow_add,pow_mul]
    ring
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb),mul_zero]

theorem primitive_sum (hζ : IsPrimitiveRoot ζ r) (hk : k ≠ 0) (hl : k < r) :
    ∑ i : Fin r, (ζ^k)^i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hk hl))
  rw [geom_sum_mul,←pow_mul,mul_comm, pow_mul,hζ.pow_eq_one,one_pow,sub_self]

theorem sieve_pf (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (P : Exp r → ℤ) :
    sieve ζ r (pf P r) = r * (P 0:ℂ) := by
  unfold pf
  rw [sieve_sum]
  have ht (h : ℕ) (hh : h ∈ range r) :
      sieve ζ r (fun b => ∑ i : Fin r, ray P r i (h+1) b) =
        (∑ i : Fin r, (ζ^(h+1))^i.val) * sieve ζ (r-(h+1)) P := by
    rw [sieve_sum,Finset.sum_mul]
    exact sum_congr rfl (fun i _ => single_ray _ _ _ (mem_range.mp hh))
  rw [sum_eq_single_of_mem (r-1) (mem_range.mpr (by omega))]
  · rw [ht _ (mem_range.mpr (by omega)),Nat.sub_add_cancel hr,hζ.pow_eq_one]
    simp [sieve,at_zero,label]
  · intro h hh hn
    rw [ht _ hh,primitive_sum hζ (by omega) (by have := mem_range.mp hh;omega),zero_mul]

#print axioms single_ray
#print axioms primitive_sum
#print axioms sieve_pf
end
end E68.Fiber
