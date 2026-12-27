import QuarticCore
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
namespace Erdos1107.Quartic
open Nat Template Finset
open scoped Pointwise
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

lemma odd_small {p b : ℕ} (hp : p.Prime)
    (hs : p=3 ∨ p=5 ∨ p=11) (hb : b=5 ∨ b=11) (n a : ℕ) :
    Hit b n (p^a) := by
  rcases hs with rfl|rfl|rfl
  · have h : ∀ t : Fin 3, ∃ y w : Fin 2, Q b 1 y.val 0 w.val ≡ t.val [MOD 3] := by
      rcases hb with rfl|rfl <;> decide
    obtain ⟨y,w,e⟩ := h ⟨_,mod_lt n (by decide)⟩
    exact prime_lift hp (by decide) (Or.inl (coprime_one_left _))
      (e.trans (mod_modEq n 3)) a
  · have h : ∀ t : Fin 5, ∃ x y z : Fin 2,
        (x.val=1 ∨ y.val=1 ∨ z.val=1) ∧ Q b x.val y.val z.val 0 ≡ t.val [MOD 5] := by
      rcases hb with rfl|rfl <;> decide
    obtain ⟨x,y,z,hu,e⟩ := h ⟨_,mod_lt n (by decide)⟩
    refine prime_lift hp (by decide) ?_ (e.trans (mod_modEq n 5)) a
    rcases hu with hx|hy|hz
    · exact Or.inl (by rw [hx];decide)
    · exact Or.inr (Or.inl (by rw [hy];decide))
    · exact Or.inr (Or.inr (Or.inl (by rw [hz];decide)))
  have h : ∀ t : Fin 11, ∃ y z : Fin 11, Q b 1 y.val z.val 0 ≡ t.val [MOD 11] := by
    rcases hb with rfl|rfl <;> decide
  obtain ⟨y,z,e⟩ := h ⟨_,mod_lt n (by decide)⟩
  exact prime_lift hp (by decide) (Or.inl (coprime_one_left _))
    (e.trans (mod_modEq n 11)) a

lemma plane {p b : ℕ} (hp : p.Prime) (h3 : p≠3) (hb : ¬ p∣b)
    (n k : ℕ) (hk : p-1≤(k+2)*@width p 4 ⟨hp⟩) :
    ∃ (x : Fin k → ℕ) (z w : ℕ), (∑ i, x i^4) + 3^5*z^4 + b^5*w^4 ≡ n [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : ¬ p∣3 := fun h => h3 ((prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h)
  have h1 : (3:ZMod p)^5 ≠ 0 := pow_ne_zero _
    (by simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp ht)
  have h2 : (b:ZMod p)^5 ≠ 0 := pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff b p).mp hb)
  have ha := pures_lower (p:=p) 4 (by decide) k
  have hB := values_card (by decide : 0<4) h1
  have hC := values_card (by decide : 0<4) h2
  have hh : (values 4 ((3:ZMod p)^5)).Nonempty := card_pos.mp (by omega)
  have hi : (values 4 ((b:ZMod p)^5)).Nonempty := card_pos.mp (by omega)
  have he : pures p 4 k + values 4 ((3:ZMod p)^5) + values 4 ((b:ZMod p)^5) = univ := by
    apply eq_univ_of_card
    refine le_antisymm (card_le_univ _) ?_
    rw [ZMod.card]
    refine le_trans ?_ (ZMod.cauchy_davenport hp (add_nonempty.mpr ⟨ha.1,hh⟩) hi)
    have hs := ZMod.cauchy_davenport hp ha.1 hh
    have hm := ha.2
    rw [add_mul] at hk
    omega
  have mem : (n:ZMod p) ∈ pures p 4 k + values 4 ((3:ZMod p)^5) +
      values 4 ((b:ZMod p)^5) := he.symm ▸ mem_univ _
  obtain ⟨u,hu,v,hv,e⟩ := mem_add.mp mem
  obtain ⟨s,hs,t,ht',rfl⟩ := mem_add.mp hu
  obtain ⟨z,_,rfl⟩ := mem_image.mp ht'
  obtain ⟨w,_,rfl⟩ := mem_image.mp hv
  obtain ⟨x,hx⟩ := pures_mem hs
  refine ⟨x,z.val,w.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  simp only [Nat.cast_add,hx,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]
  exact e

lemma odd {p b : ℕ} (hp : p.Prime) (hne : p≠2) (hb : b=5 ∨ b=11) (n a : ℕ) :
    Hit b n (p^a) := by
  by_cases hs : p=3 ∨ p=5 ∨ p=11
  · exact odd_small hp hs hb n a
  let _ : Fact p.Prime := ⟨hp⟩
  have h3 : p≠3 := by omega
  have hbp : b.Prime := by rcases hb with rfl|rfl <;> decide
  have ht : ¬p∣b := fun h => (show p≠b by omega) ((prime_dvd_prime_iff_eq hp hbp).mp h)
  have h := gap_width (p:=p) (by decide : 0<4)
  by_cases hr : 4∣p-1
  · by_cases hn : p∣n
    · have hu : p%4≠3 := by have := hp.one_lt; omega
      obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr hu
      obtain ⟨z,hz⟩ := solve_linear
        ((coprime_primes (by decide : Nat.Prime 3) hp).mpr (Ne.symm h3)) 1
      have hz' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
      simp only [Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hz'
      have hi2 : i^2= -1 := by rw [_root_.pow_two,←hi]
      have hi4 : (1+i)^4= -4 := by
        rw [show (1+i)^4=((1+i)^2)^2 by ring,add_sq,hi2]
        calc
          _ = 4*i^2 := by ring
          _ = _ := by rw [hi2];ring
      have he : Q b 1 (1+i).val z 0 ≡ 0 [MOD p] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp only [Q,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_zero,
          Nat.cast_ofNat,ZMod.natCast_zmod_val,hi4]
        rw [show (3:ZMod p)^5*z^4=3*(3*(z:ZMod p))^4 by ring,hz']
        ring
      exact prime_lift hp hne (Or.inl (coprime_one_left _))
        (he.trans (modEq_zero_iff_dvd.mpr hn).symm) a
    obtain ⟨x,z,w,e⟩ := plane hp h3 ht n 2 h.1
    rw [Fin.sum_univ_two] at e
    exact nonzero_lift hp hne hn ⟨x 0,x 1,z,w,e⟩ a
  obtain ⟨m,hm⟩ := mod_compl hp.pos 1 n
  obtain ⟨x,z,w,e⟩ := plane hp h3 ht m 1 (h.2 hr)
  rw [Fin.sum_univ_one] at e
  have e' : Q b 1 (x 0) z w ≡ n [MOD p] := by
    simpa only [Q,one_pow,add_assoc] using (e.add_left 1).trans hm
  exact prime_lift hp hne (Or.inl (coprime_one_left _)) e' a
#print axioms odd
end Erdos1107.Quartic
