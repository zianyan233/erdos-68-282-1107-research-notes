import Triple
/-! 一个三元固定型在任意模数都满射；它不能替代整数等式。 -/
namespace Erdos1107.Twisted
open Nat Finset Template
open scoped Pointwise
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Hit (c n q : ℕ) : Prop :=
  ∃ x y z : ℕ, x^3+y^3+c*z^3 ≡ n [MOD q]

def Pass (c : ℕ) : Prop := 2 ≤ c%9 ∧ c%9 ≤ 7
instance (c : ℕ) : Decidable (Pass c) := by unfold Pass; infer_instance

private lemma two_one {p x y : ℕ} (hp : p.Prime) :
    ∃ a b : ℕ, a.Coprime p ∧ a^3+b^3 ≡ x^3+y^3 [MOD p] := by
  by_cases hx : p ∣ x
  · by_cases hy : p ∣ y
    · refine ⟨1,p-1,coprime_one_left _,?_⟩
      apply ModEq.trans _ (modEq_zero_iff_dvd.mpr
        (dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide)))).symm
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have h : ((p-1:ℕ):ZMod p) = -1 := by
        rw [Nat.cast_sub hp.pos,ZMod.natCast_self,Nat.cast_one,zero_sub]
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_zero,h]
      ring
    exact ⟨y,x,(hp.coprime_iff_not_dvd.mpr hy).symm,by rw [add_comm]⟩
  exact ⟨x,y,(hp.coprime_iff_not_dvd.mpr hx).symm,ModEq.refl _⟩

private lemma start {p c : ℕ} (hp : p.Prime) (hc : p ∣ c → ¬3 ∣ p-1) (n : ℕ) :
    ∃ x y z : ℕ, x.Coprime p ∧ x^3+(y^3+c*z^3) ≡ n [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a := (c:ZMod p)
  have hl := pures_lower (p:=p) 3 (by decide) 2
  have hv : (values 3 a).Nonempty := ⟨a*0^3,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have hg := gap_width (p:=p) (by decide : 0<3)
  have hu : pures p 3 2 + values 3 a = univ := by
    apply eq_univ_of_card
    refine le_antisymm (card_le_univ _) ?_
    rw [ZMod.card]
    refine le_trans ?_ (ZMod.cauchy_davenport hp hl.1 hv)
    have hd := hl.2
    by_cases ha : a=0
    · have hj := hg.2 (hc ((ZMod.natCast_eq_zero_iff _ _).mp ha))
      have hk := card_pos.mpr hv
      omega
    have hj := values_card (by decide : 0<3) ha
    have hk := hg.1
    omega
  have hm : (n:ZMod p) ∈ pures p 3 2 + values 3 a := hu.symm ▸ mem_univ _
  obtain ⟨u,hu',v,hv',he⟩ := mem_add.mp hm
  obtain ⟨x,hx⟩ := pures_mem hu'
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv'
  have hh : (∑ i, x i^3)+c*z.val^3 ≡ n [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add,hx,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]
    exact he
  rw [Fin.sum_univ_two] at hh
  obtain ⟨b,d,hb,hd⟩ := two_one (x:=x 0) (y:=x 1) hp
  exact ⟨b,d,z.val,hb,by rw [←add_assoc]; exact (hd.add_right _).trans hh⟩

private lemma small {c : ℕ} (hc : Pass c) (n : ℕ) :
    ∃ x y z : ℕ, x.Coprime 3 ∧ x^3+(y^3+c*z^3) ≡ n [MOD 27] := by
  have f : ∀ a t : Fin 27, Pass a.val → ∃ x : Fin 9, ∃ y z : Fin 3,
      x.val.Coprime 3 ∧ x.val^3+(y.val^3+a.val*z.val^3) ≡ t.val [MOD 27] := by decide
  have h : Pass (c%27) := by
    unfold Pass
    rw [Nat.mod_mod_of_dvd _ (by decide : 9∣27)]
    exact hc
  obtain ⟨x,y,z,hx,e⟩ := f ⟨_,mod_lt c (by decide)⟩ ⟨_,mod_lt n (by decide)⟩ h
  refine ⟨x.val,y.val,z.val,hx,?_⟩
  exact (((((mod_modEq c 27).symm.mul_right (z.val^3)).add_left (y.val^3)).add_left
    (x.val^3)).trans e).trans (mod_modEq n 27)

private lemma powers {p c n x y z h : ℕ} (hp : p.Prime) (hh : 0<h)
    (hs : ∃ s, 3=h*s ∧ s.Coprime p) (hx : x.Coprime p)
    (he : x^3+(y^3+c*z^3) ≡ n [MOD h^2*p]) (k : ℕ) : Hit c n (p^k) := by
  have aux (i : ℕ) : ∃ u, u.Coprime p ∧ u^3+(y^3+c*z^3) ≡ n [MOD h^2*(p*p^i)] := by
    induction i with
    | zero => exact ⟨x,hx,by simpa using he⟩
    | succ i ih =>
      obtain ⟨u,hu,e⟩ := ih
      rw [_root_.pow_succ p i,←mul_assoc p]
      exact raise_one hp hh (Nat.mul_pos hp.pos (Nat.pow_pos hp.pos))
        (dvd_mul_right _ _) hu hs e
  obtain ⟨u,_,e⟩ := aux k
  exact ⟨u,y,z,by rw [add_assoc]; exact e.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)⟩

theorem cover {c : ℕ} (hg : Good 3 c) (hc : Pass c) (n q : ℕ) (hq : 0<q) :
    Hit c n q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases e : p=3
    · subst p
      obtain ⟨x,y,z,hx,h⟩ := small hc n
      exact powers (h:=3) hp (by decide) ⟨1,rfl,by decide⟩ hx h k
    obtain ⟨x,y,z,hx,h⟩ := start hp (hg p hp) n
    have co := (coprime_primes (by decide : Nat.Prime 3) hp).mpr (Ne.symm e)
    have he : x^3+(y^3+c*z^3) ≡ n [MOD 1^2*p] := by simpa using h
    exact powers (h:=1) hp (by decide) ⟨3,rfl,co⟩ hx he k
  | coprime q t hq ht h ih ih' =>
    obtain ⟨x,y,z,e⟩ := ih (by omega)
    obtain ⟨x',y',z',e'⟩ := ih' (by omega)
    obtain ⟨a,ha,ha'⟩ := chineseRemainder h x x'
    obtain ⟨b,hb,hb'⟩ := chineseRemainder h y y'
    obtain ⟨d,hd,hd'⟩ := chineseRemainder h z z'
    refine ⟨a,b,d,(modEq_and_modEq_iff_modEq_mul h).mp ⟨?_,?_⟩⟩
    · exact (((ha.pow 3).add (hb.pow 3)).add ((hd.pow 3).mul_left _)).trans e
    · exact (((ha'.pow 3).add (hb'.pow 3)).add ((hd'.pow 3).mul_left _)).trans e'

theorem exact {c : ℕ} (hg : Good 3 c) :
    (∀ n q : ℕ, 0<q → Hit c n q) ↔ Pass c := by
  refine ⟨fun h => ?_,cover hg⟩
  obtain ⟨x,y,z,e⟩ := h 4 9 (by decide)
  have f : ∀ a b d t : Fin 9, a.val^3+b.val^3+t.val*d.val^3 ≡ 4 [MOD 9] →
      Pass t.val := by decide
  have hh := f ⟨_,mod_lt x (by decide)⟩ ⟨_,mod_lt y (by decide)⟩
    ⟨_,mod_lt z (by decide)⟩ ⟨_,mod_lt c (by decide)⟩
    (((((mod_modEq x 9).pow 3).add ((mod_modEq y 9).pow 3)).add
      ((mod_modEq c 9).mul ((mod_modEq z 9).pow 3))).trans e)
  change Pass (c%9) at hh
  simpa only [Pass,Nat.mod_mod] using hh

theorem sixteen (n q : ℕ) (hq : 0<q) : Hit 16 n q := by
  apply cover _ (by decide) n q hq
  intro p hp he
  have e := hp.dvd_of_dvd_pow (show p∣2^4 from he)
  rw [(prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp e]
  decide

theorem arbitrary_tail {t : ℕ} (ht : Full 3 t) (n q : ℕ) (hq : 0<q) :
    ∃ x y z : ℕ, x^3+y^3+16*z^3+t ≡ n [MOD q] ∧
      SumOfRPowerful 3 (x^3+y^3+16*z^3+t) := by
  obtain ⟨m,hm⟩ := mod_compl hq t n
  obtain ⟨x,y,z,e⟩ := sixteen m q hq
  refine ⟨x,y,z,(e.add_right _).trans (by rwa [add_comm] at hm),?_⟩
  refine ⟨[x^3,y^3,16*z^3,t],by simp,?_,by simp [add_assoc]⟩
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact full_pow _ _
  · exact full_pow _ _
  · exact full_mul (full_of_le_full 3 16 (by decide : 3≤4) (full_pow 2 4)) (full_pow z 3)
  · exact ht

#print axioms exact
#print axioms sixteen
#print axioms arbitrary_tail
end Erdos1107.Twisted
