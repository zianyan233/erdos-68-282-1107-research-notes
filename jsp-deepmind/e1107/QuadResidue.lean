import Raise
import Mathlib.Tactic.Positivity

/-! 不要求靶根 H 是模 Q 的单位。将 (H,Q) 留给各线性因子承担。 -/
namespace Erdos1107.Quadrature
open Nat Template

def clean (r Q t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ t → p ∣ Q ∨ p^r ∣ t

lemma clear_residue {Q B : ℕ} (hq : 0 < Q) (hb : B.Coprime Q) (r H : ℕ) :
    ∃ t, 0 < t ∧ t ≤ Q^(2*r+1) ∧ clean r Q t ∧ B*t ≡ H [MOD Q] := by
  let d := H.gcd Q
  let q := Q / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have dv : d ∣ Q := gcd_dvd_right _ _
  have du : d ∣ H := gcd_dvd_left _ _
  have he : d*q = Q := Nat.mul_div_cancel' dv
  have hq' : 0 < q := Nat.div_pos (Nat.le_of_dvd hq dv) hd
  have hu : (H/d).Coprime q := coprime_div_gcd_div_gcd hd
  have hv : B.Coprime q := hb.of_dvd_right (he ▸ (dvd_mul_left q d) : q ∣ Q)
  obtain ⟨x,hx⟩ := solve_linear hv (H/d)
  have hc : (B*x).Coprime q := hx.gcd_eq.trans hu
  obtain ⟨z,hz,hzq,hf,hs⟩ := unit_full hq' (hc.of_dvd_left (dvd_mul_left _ _)) r
  refine ⟨d*z, Nat.mul_pos hd hz, ?_, ?_, ?_⟩
  · calc
      d*z ≤ d^(2*r+1)*q^(2*r+1) :=
        Nat.mul_le_mul (Nat.le_self_pow (by omega) d) hzq
      _ = _ := by rw [← mul_pow,he]
  · intro p hp hpz
    rcases hp.dvd_mul.mp hpz with h|h
    · exact Or.inl (h.trans dv)
    · exact Or.inr (dvd_mul_of_dvd_right (hf p (mem_primeFactors.mpr ⟨hp,h,hz.ne'⟩)) _)
  · have h := (((hs.mul_left B).trans hx).mul_left' d)
    rw [he,mul_left_comm d B,Nat.mul_div_cancel' du] at h
    exact h

lemma split_target {Q B r H : ℕ} (hq : 0 < Q) (hb : B.Coprime Q)
    (hh : B*Q^(2*r+1) < H) :
    ∃ t u, 0 < t ∧ 0 < u ∧ clean r Q t ∧ H = B*t+Q*u := by
  obtain ⟨t,ht,htq,hc,hm⟩ := clear_residue hq hb r H
  have hl := lt_of_le_of_lt (Nat.mul_le_mul_left B htq) hh
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hl.le).mp hm
  refine ⟨t,u,ht,?_,hc,?_⟩
  · by_contra! h
    rw [show u = 0 by omega,mul_zero] at hu
    omega
  · omega

theorem clean_term {r Q t L : ℕ} (hc : clean r Q t)
    (h : ∀ p : ℕ, p.Prime → p ∣ Q → p ∣ t → p ∣ L) :
    Full r (t*L^r) := by
  intro p hp
  obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hp
  have ok : p ∣ L → p^r ∣ t*L^r :=
    fun hd => dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd _) _
  rcases pp.dvd_mul.mp pd with pt | pl
  · rcases hc p pp pt with pq | pd'
    · exact ok (h p pp pq pt)
    · exact dvd_mul_of_dvd_left pd' _
  · exact ok (pp.dvd_of_dvd_pow pl)

#print axioms clear_residue
#print axioms split_target
#print axioms clean_term
end Erdos1107.Quadrature
