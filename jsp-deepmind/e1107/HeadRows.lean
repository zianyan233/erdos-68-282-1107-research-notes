import HeadUnits

namespace Erdos1107.Heads
open Nat Quadrature

lemma plus_factor {s d : ℕ} (hf : Full 3 s) (hd : d ∣ s) : Full 3 (d*s) := by
  intro p hp
  obtain ⟨hp,h,h0⟩ := mem_primeFactors.mp hp
  have he : p ∣ s := (hp.dvd_mul.mp h).elim (fun h => h.trans hd) id
  exact dvd_mul_of_dvd_right (hf p
    (mem_primeFactors.mpr ⟨hp,he,(mul_ne_zero_iff.mp h0).2⟩)) _

lemma high (a n : ℕ) (h : 3≤n) : Full 3 (a^n) :=
  full_of_le_full _ _ h (full_pow _ _)

lemma head {x y z v : ℕ} (hx : Full 3 x) (hy : y ∣ v) :
    Full 3 (x*y*z^3*v^4) := by
  rw [show x*y*z^3*v^4=x*z^3*(y*v^4) by ring]
  exact full_mul (full_mul hx (full_pow _ _)) (plus_factor (high _ _ (by decide))
    (dvd_pow hy (by decide : 4≠0)))

lemma weighted {x w q L : ℕ} (hx : Full 3 x) (hc : clean 3 q w)
    (he : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ w → p ∣ x ∨ p ∣ L) :
    Full 3 (x*w*L^3) := by
  intro p hp
  obtain ⟨hp,h,h0⟩ := mem_primeFactors.mp hp
  have hx0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h0).1).1
  have he' : p^3 ∣ w ∨ p ∣ x ∨ p ∣ L := by
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact Or.inr (Or.inl h)
      exact (hc p hp h).elim (fun hd => Or.inr (he p hp hd h)) Or.inl
    exact Or.inr (Or.inr (hp.dvd_of_dvd_pow h))
  rcases he' with h|h|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (hx p (mem_primeFactors.mpr ⟨hp,h,hx0⟩)) _) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _

variable {r b t u y w j i : ℕ}

lemma two_tail (ht : t=K r b*w) (hu : u=j*t+y*V r b*i)
    (ha : Full 3 (A r b)) (hb : Full 3 b) (hc : clean 3 (W r b y) w) :
    Full 3 (C₁ r b*w*(L r b*t+2*b*u)^3) ∧
    Full 3 (C₂ r b*w*(2*A r b*u+3*Q r b*t)^3) := by
  have f₁ : Full 3 (C₁ r b) := full_mul (full_mul (full_mul
    (high _ _ (by decide)) ha) (full_pow _ _)) (high _ _ (by decide))
  have f₂ : Full 3 (C₂ r b) := full_mul (full_mul (full_mul
    (full_pow _ _) hb) (full_pow _ _)) (high _ _ (by decide))
  have h0 {p : ℕ} (hp : p.Prime) (hd : p ∣ W r b y) (he : p ∣ w) :
      p ∣ t ∧ (p ∣ 2 ∨ p ∣ A r b ∨ p ∣ b ∨ p ∣ u) := by
    have hh : p ∣ t := ht.symm ▸ dvd_mul_of_dvd_right he _
    refine ⟨hh,?_⟩
    rcases hp.dvd_mul.mp hd with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact Or.inl (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h))
      exact Or.inr ((hp.dvd_mul.mp h).imp_right Or.inl)
    exact Or.inr (Or.inr (Or.inr (hu.symm ▸ dvd_add (dvd_mul_of_dvd_right hh _)
      (dvd_mul_of_dvd_left h _))))
  constructor
  · apply weighted f₁ hc
    intro p hp hd he
    obtain ⟨ht,h⟩ := h0 hp hd he
    by_cases hA : p ∣ A r b
    · exact Or.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA _) _) _)
    refine Or.inr (dvd_add (dvd_mul_of_dvd_right ht _) ?_)
    rcases h with h|h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · contradiction
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    exact dvd_mul_of_dvd_right h _
  · apply weighted f₂ hc
    intro p hp hd he
    obtain ⟨ht,h⟩ := h0 hp hd he
    by_cases hB : p ∣ b
    · exact Or.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB _) _) _)
    refine Or.inr (dvd_add ?_ (dvd_mul_of_dvd_right ht _))
    rcases h with h|h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · contradiction
    exact dvd_mul_of_dvd_right h _

#print axioms plus_factor
#print axioms head
#print axioms weighted
#print axioms two_tail
end Erdos1107.Heads
