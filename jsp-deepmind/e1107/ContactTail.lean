import LastLinear
import ContactScale

/-! 解线性尾项 W=FH+GS，限制 0<2NS≤H 及 S 的同余类。 -/
namespace Erdos1107.Contact
open Nat Filter

lemma thick_gcd {n F G U : ℕ} (ht : Thick n F G)
    (hc : (F+G*U).Coprime n) : Full 3 (Nat.gcd (F+G*U) (G*(G*n))) := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp hp
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  have he : ¬p ∣ n := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left ha)
  have hg : p ∣ G := (hp.dvd_mul.mp hb).elim id (fun h => (hp.dvd_mul.mp h).resolve_right he)
  obtain ⟨hf,hg'⟩ := ht p hp hg he
  exact Nat.dvd_gcd (dvd_add hf (dvd_mul_of_dvd_left hg' _)) (dvd_mul_of_dvd_left hg' _)

theorem solve_tail {n N F G U : ℕ} (hn : 0<n) (hN : 0<N) (hw : 4*N≤G)
    (ht : Thick n F G) (hc : (F+G*U).Coprime n) :
    ∀ᶠ H : ℕ in atTop, ∃ S : ℕ, 0<S ∧ 2*(N*S)≤H ∧ S ≡ U*H [MOD n] ∧
                       Full 3 (S^5*(F*H+G*S)) := by
  have hg : 0<G := by omega
  have hp : 0<G*(G*n) := by positivity
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (Flex.Contact.cutoff (F+1) (G*(G*n)))] with H hH hH'
  obtain ⟨W,_,hl,hr,he,hs⟩ := Flex.Contact.pick (F+1) hp (thick_gcd ht hc) hH'
  rw [add_mul,mul_assoc G] at he
  rw [add_mul,one_mul] at hl
  rw [add_mul,add_mul,one_mul] at hr
  have hf : F*H ≡ W [MOD G] := by
    exact (by simp :
      F*H ≡ F*H+G*(U*H) [MOD G]).trans (he.symm.of_dvd (dvd_mul_right _ _))
  obtain ⟨S,hS⟩ := hf.dvd'
  have es : W=F*H+G*S := by omega
  rw [es] at he hs hl hr
  have em : S ≡ U*H [MOD G*n] := ModEq.mul_left_cancel' hg.ne' (he.add_left_cancel' _)
  refine ⟨S,?_,?_,em.of_dvd (dvd_mul_left _ _),hs S ?_⟩
  · by_contra! h
    rw [show S=0 by omega,mul_zero] at hl
    omega
  · have h := Nat.mul_le_mul_right S hw
    rw [mul_assoc] at h
    omega
  intro p pp hd hd'
  have h : p ∣ G*n := (pp.dvd_mul.mp hd).elim (fun h => dvd_mul_of_dvd_left h _) id
  exact (em.dvd_iff h).mpr (dvd_mul_of_dvd_right hd' _)

theorem Scale.last {n N F G' m E : ℕ} {k b : ℚ} {w l g : ZMod n}
    (s : Scale n m E N F G' k b) (hn : 0<n) (hw : IsUnit w)
    (hp : Red n (P m k b) l) (hg : Red n (Q m k b) g)
    (hu : IsUnit (w*l-g)) :
    ∀ᶠ H : ℕ in atTop, ∃ S : ℕ, 0<S ∧ 2*(N*S)≤H ∧ w*↑(N*S)= -(H:ZMod n) ∧
        Full 3 (S^5*(F*H+G'*S)) := by
  obtain ⟨U,hU⟩ := choose_U hn hw s.unit
  filter_upwards [solve_tail hn s.pos s.wide s.thick (s.left_unit hU hp hg hu)]
      with H hH
  obtain ⟨S,hs,hl,he,hf⟩ := hH
  refine ⟨S,hs,hl,?_,hf⟩
  rw [Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ _).mpr he,Nat.cast_mul,
    ←mul_assoc,←mul_assoc,hU,neg_one_mul]

#print axioms thick_gcd
#print axioms solve_tail
#print axioms Scale.last
end Erdos1107.Contact
