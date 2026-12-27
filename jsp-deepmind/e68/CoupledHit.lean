import CoupledLocal
namespace E68.Coupled
noncomputable section
set_option maxHeartbeats 1700000

variable {p k l m r : ℕ}

def part (k l m : ℕ) : ℚ := (m:ℚ)^l / (m.factorial:ℚ)^k

theorem regular.part_low (hp : p.Prime) (hm : m < p) (k l : ℕ) :
    regular p (part k l m) := by
  rw [part,div_eq_mul_inv,←inv_pow]
  exact ((regular.nat hp m).pow hp l).mul hp ((regular.inv_fact hp hm).pow hp k)

theorem factorial_prev (hp : p.Prime) :
    (p.factorial:ℚ) = (p:ℚ) * ((p-1).factorial:ℚ) := by
  exact_mod_cast (show p.factorial = p * (p-1).factorial by
    have h := Nat.factorial_succ (p-1)
    rwa [Nat.sub_add_cancel hp.pos] at h)

theorem regular.part_edge (hp : p.Prime) (he : k ≤ r+l) :
    regular p ((p:ℚ)^r * part k l p) := by
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
  rw [part,factorial_prev hp,mul_pow,←mul_div_assoc,←pow_add,ht,pow_add,
    mul_div_mul_left _ _ (pow_ne_zero _ hn),div_eq_mul_inv,←inv_pow]
  exact ((regular.nat hp p).pow hp t).mul hp
    ((regular.inv_fact hp (by have := hp.pos;omega : p-1 < p)).pow hp k)

theorem part_pole {x : ℚ} (hp : p.Prime) (hx : regular p x⁻¹) (hn : x ≠ 0)
    (he : k = r+l+1) :
    ¬ regular p ((p:ℚ)^r * (x * part k l p)) := by
  intro ht
  have h1 := ((ht.mul hp hx).mul hp ((regular.nat hp (p-1).factorial).pow hp k))
  have h2 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh : (p:ℚ)^r * (x * part k l p) * x⁻¹ * ((p-1).factorial:ℚ)^k = (p:ℚ)⁻¹ := by
    rw [part,factorial_prev hp,mul_pow]
    field_simp
    rw [he,pow_succ,pow_add]
  rw [hh] at h1
  exact pole hp h1

#print axioms regular.part_edge
#print axioms part_pole
end
end E68.Coupled
