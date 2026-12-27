import SailPole
import Mathlib.Algebra.Polynomial.Identities
namespace E68.Sail
open E68.Coupled E68.Prism Polynomial Finset
noncomputable section
set_option maxHeartbeats 2300000

abbrev incl : Poly →+* Series := coeToPowerSeries.ringHom
abbrev view (P : Polynomial Poly) (f : Series) : Series := P.eval₂ incl f
theorem poly_full (P : Poly) :
    ∃ B : ℕ, ∀ p>B, Nat.Prime p → full p (incl P) := by
  refine ⟨(range (P.natDegree+1)).sup (fun i => (P.coeff i).den),?_⟩
  intro p hp h i
  rw [incl,coeToPowerSeries.ringHom_apply,cf,Polynomial.coeff_coe]
  by_cases hm : i≤P.natDegree
  · exact regular.den ((le_sup (f:=fun i => (P.coeff i).den)
      (mem_range.mpr (Nat.lt_succ_of_le hm))).trans_lt hp)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)];exact regular.zero h

theorem view_full (P : Polynomial Poly) :
    ∃ B : ℕ, ∀ p>B, Nat.Prime p → ∀ f : Series, full p f → full p (view P f) := by
  induction P using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨b,hb⟩ := hF
    obtain ⟨c,hc⟩ := hG
    refine ⟨b+c,?_⟩
    intro p hp h f hf
    rw [view,eval₂_add]
    exact (hb p (by omega) h f hf).add h (hc p (by omega) h f hf)
  | monomial m a =>
    obtain ⟨b,hb⟩ := poly_full a
    refine ⟨b,?_⟩
    intro p hp h f hf
    rw [view,eval₂_monomial]
    exact (hb p hp h).mul h (hf.pow h m)

theorem early {f : Series} (hf : f ≠ 0) :
    ∃ l : ℕ, ∃ g : Series, f=z^l*g ∧ cf 0 g ≠ 0 := by
  classical
  have he : ∃ j, cf j f ≠ 0 := by
    by_contra! h
    exact hf (PowerSeries.ext (fun j => by rw [map_zero];exact h j))
  let l := Nat.find he
  have ha : z^l ∣ f := PowerSeries.X_pow_dvd_iff.mpr (fun j hj =>
    not_ne_iff.mp (Nat.find_min he hj))
  obtain ⟨g,hg⟩ := ha
  refine ⟨l,g,hg,?_⟩
  have hb : cf l f ≠ 0 := Nat.find_spec he
  have hu : cf l (z^l*g)=cf 0 g := by simpa using PowerSeries.coeff_X_pow_mul g l 0
  rwa [hg,hu] at hb

theorem starts {f : Series} (t : ℕ) :
    ∃ g : Series, f - (PowerSeries.trunc t f:Series)=z^t*g ∧ cf 0 g=cf t f := by
  have he : z^t ∣ f-(PowerSeries.trunc t f:Series) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,ite_eq_left hi,sub_self]
  obtain ⟨g,hg⟩ := he
  refine ⟨g,hg,?_⟩
  have hc := congrArg (cf (0+t)) hg
  rw [cf,PowerSeries.coeff_X_pow_mul,zero_add,map_sub,Polynomial.coeff_coe,
    PowerSeries.coeff_trunc,ite_eq_right (by omega),sub_zero] at hc
  exact hc.symm

theorem taylor_line {P : Polynomial Poly} {f g w : Series} {l t : ℕ}
    (hf : view P f = 0) (hd : view (derivative P) f = z^l*g)
    (hw : f-(PowerSeries.trunc t f:Series)=z^t*w) (hl : l<t) :
    cf (l+t) (view P (PowerSeries.trunc t f:Series)) = -(cf 0 g * cf 0 w) := by
  obtain ⟨k,hk⟩ := binomExpansion (P.map incl) f (-(z^t*w))
  have he : f + -(z^t*w)=(PowerSeries.trunc t f:Series) := by rw [←hw];ring
  rw [he,derivative_map,eval_map,eval_map,eval_map] at hk
  unfold view at hf hd
  rw [hf,hd,zero_add,show z^l*g * -(z^t*w)= -(z^(l+t)*(g*w)) by rw [pow_add];ring] at hk
  have hdv : z^(2*t) ∣ k * (-(z^t*w))^2 :=
    ⟨k * w^2,by rw [mul_comm 2 t,pow_mul];ring⟩
  have hz := PowerSeries.X_pow_dvd_iff.mp hdv (l+t) (by omega)
  rw [view,hk,map_add,hz,add_zero,map_neg]
  have hu : cf (l+t) (z^(l+t)*(g*w))=cf 0 (g*w) := by
    simpa using PowerSeries.coeff_X_pow_mul (g*w) (l+t) 0
  rw [hu];simp [cf]

theorem free_step {f : Series} (ha : ∀ p : ℕ, p.Prime → firstPole p (2*p) f)
    (P : Polynomial Poly) (hf : view P f = 0) : view (derivative P) f = 0 := by
  by_contra hn
  obtain ⟨l,g,hg,h0⟩ := early hn
  obtain ⟨b,hb⟩ := view_full P
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (b+l+(cf 0 g).num.natAbs+1)
  obtain ⟨w,hw,hv⟩ := starts (f:=f) (2*p)
  have hx := ha p h
  have hy := hb p (by omega) h _ (hx.trim h) (l+2*p)
  rw [taylor_line hf hg hw (by omega),hv] at hy
  have hu := hy.neg.mul h (regular.inv h0 (by omega))
  rw [neg_neg,mul_comm (cf 0 g),mul_assoc,mul_inv_cancel₀ h0,mul_one] at hu
  exact hx.2 hu

theorem free {f : Series} (ha : ∀ p : ℕ, p.Prime → firstPole p (2*p) f)
    (P : Polynomial Poly) (hf : view P f = 0) : P=0 := by
  by_cases hp : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp] at hf ⊢
    rw [view,eval₂_C,incl,coeToPowerSeries.ringHom_apply,Polynomial.coe_eq_zero_iff] at hf
    rw [hf,map_zero]
  · have hd := free ha (derivative P) (free_step ha P hf)
    exact (hp (derivative_eq_zero.mp hd)).elim
termination_by P.natDegree
decreasing_by exact natDegree_derivative_lt hp

theorem quotient_free (P : Polynomial Poly) (hf : view P quotient = 0) : P=0 :=
  free (fun _ h => quotient_pole h) P hf

end
#print axioms taylor_line
#print axioms free
#print axioms quotient_free
end E68.Sail
