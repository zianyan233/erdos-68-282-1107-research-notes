import TemplateCore
/-! 三个立方的精确同余条件：唯一缺口在模 9 的 4 与 5。 -/
namespace Erdos1107.Three
open Nat Finset Template
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def OK (n : ℕ) : Prop := n%9≠4 ∧ n%9≠5
instance (n : ℕ) : Decidable (OK n) := by unfold OK; infer_instance

def rep (n q : ℕ) : Prop := ∃ x y z : ℕ, x^3+y^3+z^3 ≡ n [MOD q]

lemma three_mod (x y z : ℕ) : OK (x^3+y^3+z^3) := by
  have f : ∀ a b c : Fin 9, OK (a.val^3+b.val^3+c.val^3) := by decide
  have e := (((mod_modEq x 9).pow 3).add ((mod_modEq y 9).pow 3)).add ((mod_modEq z 9).pow 3)
  unfold OK
  rw [← (show _%9=_%9 from e)]
  exact f ⟨_,mod_lt x (by decide)⟩ ⟨_,mod_lt y (by decide)⟩ ⟨_,mod_lt z (by decide)⟩

private lemma mod_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ x y z : ℕ, x.Coprime p ∧ x^3+(y^3+z^3) ≡ n [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hd : p∣n
  · refine ⟨1,p-1,0,coprime_one_left _,?_⟩
    apply ModEq.trans _ (modEq_zero_iff_dvd.mpr hd).symm
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h : ((p-1:ℕ):ZMod p) = -1 := by
      rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one,zero_sub]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_zero,h]
    ring
  have hu : pures p 3 3 = univ := by
    apply eq_univ_of_card
    refine le_antisymm (card_le_univ _) ?_
    rw [ZMod.card]
    have g := (gap_width (p:=p) (r:=3) (by decide)).1
    have e := (pures_lower (p:=p) 3 (by decide) 3).2
    omega
  obtain ⟨x,hx⟩ := pures_mem (show (n:ZMod p) ∈ pures p 3 3 from hu.symm ▸ mem_univ _)
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp hx
  rw [Fin.sum_univ_three] at e
  by_cases h0 : p ∣ x 0
  · by_cases h1 : p∣x 1
    · have h2 : ¬ p∣x 2 := by
        intro h2
        exact hd ((e.dvd_iff (dvd_refl p)).mp (dvd_add
          (dvd_add (dvd_pow h0 (by decide)) (dvd_pow h1 (by decide))) (dvd_pow h2 (by decide))))
      refine ⟨x 2,x 0,x 1,(hp.coprime_iff_not_dvd.mpr h2).symm,?_⟩
      rw [add_comm]
      exact e
    refine ⟨x 1,x 0,x 2,(hp.coprime_iff_not_dvd.mpr h1).symm,?_⟩
    rw [← add_assoc,add_comm (x 1^3)]
    exact e
  exact ⟨x 0,x 1,x 2,(hp.coprime_iff_not_dvd.mpr h0).symm,by rwa [← add_assoc]⟩

private lemma mod_27 {n : ℕ} (hn : OK n) :
    ∃ x y z : ℕ, x.Coprime 3 ∧ x^3+(y^3+z^3) ≡ n [MOD 27] := by
  have f : ∀ a : Fin 27, OK a.val → ∃ x : Fin 9, ∃ y z : Fin 3,
      x.val.Coprime 3 ∧ x.val^3+(y.val^3+z.val^3) ≡ a.val [MOD 27] := by decide
  have h : OK (n%27) := by
    unfold OK
    rw [Nat.mod_mod_of_dvd _ (by decide : 9∣27)]
    exact hn
  obtain ⟨x,y,z,hx,e⟩ := f ⟨_,mod_lt n (by decide)⟩ h
  exact ⟨_,_,_,hx,e.trans (mod_modEq n 27)⟩

private lemma lift3 {n p x y z h : ℕ} (hp : p.Prime) (hh : 0<h)
    (hs : ∃ s, 3=h*s ∧ s.Coprime p) (hx : x.Coprime p)
    (he : x^3+(y^3+z^3) ≡ n [MOD h^2*p]) (a : ℕ) : rep n (p^a) := by
  have aux (k : ℕ) : ∃ u, u.Coprime p ∧ u^3+(y^3+z^3) ≡ n [MOD h^2*(p*p^k)] := by
    induction k with
    | zero => exact ⟨x,hx,by simpa using he⟩
    | succ k ih =>
      obtain ⟨u,hu,e⟩ := ih
      rw [_root_.pow_succ p k,← mul_assoc p]
      exact raise_one hp hh (Nat.mul_pos hp.pos (Nat.pow_pos hp.pos))
        (dvd_mul_right _ _) hu hs e
  obtain ⟨u,_,e⟩ := aux a
  exact ⟨u,y,z,by rw [add_assoc]; exact e.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)⟩

theorem triple {n : ℕ} (hn : OK n) (q : ℕ) (hq : 0<q) : rep n q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases e : p=3
    · subst p
      obtain ⟨x,y,z,hx,h⟩ := mod_27 hn
      exact lift3 (h:=3) hp (by decide) ⟨1,rfl,by decide⟩ hx h k
    obtain ⟨x,y,z,hx,h⟩ := mod_prime hp n
    have co := (coprime_primes (by decide : Nat.Prime 3) hp).mpr (Ne.symm e)
    exact lift3 (h:=1) hp (by decide) ⟨3,rfl,co⟩ hx (by simpa using h) k
  | coprime q t hq ht h ih ih' =>
    obtain ⟨x,y,z,e⟩ := ih (by omega)
    obtain ⟨x',y',z',e'⟩ := ih' (by omega)
    obtain ⟨a,ha,ha'⟩ := chineseRemainder h x x'
    obtain ⟨b,hb,hb'⟩ := chineseRemainder h y y'
    obtain ⟨c,hc,hc'⟩ := chineseRemainder h z z'
    refine ⟨a,b,c,(modEq_and_modEq_iff_modEq_mul h).mp ⟨?_,?_⟩⟩
    · exact (((ha.pow 3).add (hb.pow 3)).add (hc.pow 3)).trans e
    · exact (((ha'.pow 3).add (hb'.pow 3)).add (hc'.pow 3)).trans e'

theorem exact_criterion (n : ℕ) : (∀ q, 0<q → rep n q) ↔ OK n := by
  refine ⟨?_,triple⟩
  intro h
  obtain ⟨x,y,z,e⟩ := h 9 (by decide)
  unfold OK
  rw [← (show _%9=_%9 from e)]
  exact three_mod _ _ _

#print axioms three_mod
#print axioms triple
#print axioms exact_criterion
end Erdos1107.Three
