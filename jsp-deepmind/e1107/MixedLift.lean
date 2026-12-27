import MixedSieve
import Mathlib.FieldTheory.Finite.Basic

/-! BE：Q 可含任意素数幂，既允许与原模数重合，也允许不相交。 -/
namespace Erdos1107.Flex.Mixed
open Nat Template

lemma cube_new {p A : ℕ} (hp : p.Prime) (h3 : p%3=2) (ha : A.Coprime p) (U : ℕ) :
    ∃ y : ℕ, A*y^3 ≡ U [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := solve_linear ha U
  let a := (2*p-1)/3
  have he : a*3=p+(p-1) := by dsimp [a];omega
  have h : (x^a)^3 ≡ x [MOD p] := by
    rw [← pow_mul,he,← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [pow_add,ZMod.pow_card,mul_comm,← _root_.pow_succ,
        Nat.sub_add_cancel hp.pos,ZMod.pow_card]
  exact ⟨x^a,(h.mul_left A).trans hx⟩


lemma step_three {M A U t : ℕ} (hm : 0<M) (h9 : 9∣M) (hu : ¬3∣U)
    (ht : A*t^3 ≡ U [MOD M]) : ∃ y : ℕ, A*y^3 ≡ U [MOD M*3] := by
  have hp : Nat.Prime 3 := by decide
  have hd : 3∣M := (by decide : 3∣9).trans h9
  have hin : ¬ 3 ∣ A*t^3 := fun e => hu ((ht.dvd_iff hd).mp e)
  have ha := (hp.coprime_iff_not_dvd.mpr (show ¬3∣A from fun e =>
    hin (dvd_mul_of_dvd_left e _))).symm
  have hx := (hp.coprime_iff_not_dvd.mpr (show ¬3∣t from fun e =>
    hin (dvd_mul_of_dvd_right (dvd_pow e (by decide : 3≠0)) _))).symm
  obtain ⟨u,hu'⟩ := mod_compl (Nat.mul_pos hm hp.pos) (A*t^3) U
  have heu : M ∣ u := by
    apply modEq_zero_iff_dvd.mp
    apply ModEq.add_left_cancel' (A*t^3)
    rw [add_zero]
    exact (hu'.of_dvd (dvd_mul_right _ _)).trans ht.symm
  obtain ⟨v,rfl⟩ := heu
  obtain ⟨z,hz⟩ := solve_linear (ha.mul_left (hx.pow_left 2)) v
  obtain ⟨m,e⟩ := h9
  let D := 3*m*z
  refine ⟨t+D,?_⟩
  have eq : A*(t+D)^3 = A*t^3+M*(A*t^2*z)+(M*3)*(A*t*m*z^2+A*m^2*z^3) := by
    rw [e];unfold D;ring
  rw [eq]
  have he : (M*3)*(A*t*m*z^2+A*m^2*z^3) ≡ 0 [MOD M*3] :=
    modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)
  simpa only [add_zero] using (((hz.mul_left' M).add_left (A*t^3)).add he).trans
    (show A*t^3+M*v+0 ≡ U [MOD M*3] from by rw [add_zero];exact hu')

def compatible (B Q A U : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Q → (¬p∣B) → ∃ x : ℕ, A*x^3 ≡ U [MOD p]

lemma mixed_step {p B M A U t : ℕ} (hp : p.Prime) (h9 : 9∣B) (hb : B∣M)
    (hm : 0<M) (hu : U.Coprime p) (hroot : ¬p∣B → ∃ x : ℕ, A*x^3 ≡ U [MOD p])
    (ht : A*t^3 ≡ U [MOD M]) :
    ∃ y : ℕ, A*y^3 ≡ U [MOD M*p] := by
  have hU := hp.coprime_iff_not_dvd.mp hu.symm
  by_cases h : p∣M
  · by_cases h3 : 3∣p
    · have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3
      subst p
      exact step_three hm (h9.trans hb) hU ht
    exact tail_step hp hm h h3 hU ht
  obtain ⟨x,hx⟩ := hroot fun e => h (e.trans hb)
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm
  obtain ⟨y,hy,hz⟩ := chineseRemainder hc t x
  exact ⟨y,(modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨((hy.pow 3).mul_left A).trans ht,((hz.pow 3).mul_left A).trans hx⟩⟩

theorem mixed_lift {B Q M A U t : ℕ} (hq : 0<Q) (hi : compatible B Q A U)
    (h9 : 9∣B) (hb : B∣M) (hm : 0<M) (hu : U.Coprime Q) (ht : A*t^3 ≡ U [MOD M]) :
    ∃ y : ℕ, A*y^3 ≡ U [MOD M*Q] := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases h : Q=1
    · exact ⟨t,by rw [h,mul_one];exact ht⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have h3 := hi p hp hd
    obtain ⟨R,he⟩ := hd
    have hr : 0<R := by by_contra! e;rw [show R=0 by omega,mul_zero] at he;omega
    have hlt : R<Q := by rw [he];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    have hd : p∣Q := ⟨R,he⟩
    have hR : R∣Q := he.symm ▸ dvd_mul_left _ _
    have hi' : compatible B R A U := fun q hq' hd => hi q hq' (hd.trans hR)
    obtain ⟨z,hz⟩ := ih R hlt hr hi' (hu.of_dvd_right hR)
    rw [he,mul_comm p R,← mul_assoc]
    exact mixed_step hp h9 (dvd_mul_of_dvd_left hb R)
      (Nat.mul_pos hm hr) (hu.of_dvd_right hd) h3 hz

def twists (B Q X : ℕ) : Prop :=
  ∀ A U : ℕ, A.Coprime Q → U.Coprime Q →
    ∃ C : ℕ, 0<C ∧ C≤X ∧ Full 3 C ∧ C ≡ 1 [MOD B] ∧ compatible B Q (A*C) U

def tame (Q : ℕ) := ∀ p : ℕ, p.Prime → p∣Q → p%3≠1

theorem tame_twists {B Q : ℕ} (h3 : 3∣B) (h : tame Q) : twists B Q 1 := by
  intro A U ha _
  refine ⟨1,by decide,le_rfl,by simp [Nat.Full],ModEq.refl _,?_⟩
  rw [mul_one]
  intro p hp hd hb
  have h0 : ¬ 3∣p := by
    intro e
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp e
    exact hb (he ▸ h3)
  have h1 := h p hp hd
  exact cube_new hp (by omega) (ha.of_dvd_right hd) _

lemma absorbs {G K Q : ℕ} (hg : 0<G) (hf : Full 3 G) (he : K^5=G*Q)
    (l : ℕ) (hl : l.Prime) (h : l∣K*Q) (hn : ¬l∣Q) : l^3∣G := by
  have hk := (hl.dvd_mul.mp h).resolve_right hn
  have hgq : l∣G*Q := he ▸ dvd_pow hk (by decide : 5≠0)
  exact hf l (mem_primeFactors.mpr ⟨hl,(hl.dvd_mul.mp hgq).resolve_right hn,hg.ne'⟩)

theorem mixed_seed {G K Q B U p X : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hb : 0<B)
    (hd : p ∣ B) (hu : ¬p ∣ U) (h8 : 8 ∣ B)
    (hg : 0<G) (hf : Full 3 G) (he : K^5=G*Q)
    (hq : 0<Q) (h9 : 9∣B) (hi : twists B Q X) (hc : U.Coprime Q)
    (hs : ∀ l : ℕ, l.Prime → l ∣ B → l ∣ U → l ∣ K*Q ∨ (l=2 ∧ l^3 ∣ U))
    (s : ℕ) :
    ∃ A R z : ℕ, 0<A ∧ A≤cost B Q*X ∧ 0<R ∧ R≤cost B Q ∧
      (∀ t, t ≡ z [MOD B*p^s*Q*R] → A*t^3 ≡ U [MOD B*p^s*Q] ∧ Full 3 (G*A*t^3)) := by
  obtain ⟨A,ha,ha',heA,hAQ⟩ := representative hb ((by decide : 2∣8).trans h8) hq ((by decide : 3∣9).trans h9) hc
  obtain ⟨C,hC,hCX,hCF,hC1,hm⟩ := hi A U hAQ hc
  have hac : A*C ≡ U [MOD B] := (by simpa using hC1.mul_left A : A*C ≡ A [MOD B]).trans heA
  obtain ⟨y,hy⟩ := tail_lift hp hp5 hb hd hu hac s
  obtain ⟨x,hx⟩ := mixed_lift hq hm h9 (dvd_mul_right _ _) (Nat.mul_pos hb (Nat.pow_pos hp.pos)) hc hy
  let R := out A B
  have hr := out_coprime A B
  have hcp : R.Coprime (B*p^s*Q) :=
    (hr.mul_right ((hr.of_dvd_right hd).pow_right s)).mul_right
      (hAQ.of_dvd_left (out_dvd A B))
  obtain ⟨z,hzx,hzr⟩ := chineseRemainder hcp.symm x 0
  refine ⟨A*C,R,z,Nat.mul_pos ha hC,Nat.mul_le_mul ha' hCX,out_pos ha _,
    (Nat.le_of_dvd ha (out_dvd A B)).trans ha',?_⟩
  intro t ht
  have htx := (ht.of_dvd (dvd_mul_right _ _)).trans hzx
  have hdt : R ∣ t := modEq_zero_iff_dvd.mp ((ht.of_dvd (dvd_mul_left _ _)).trans hzr)
  refine ⟨((htx.pow 3).mul_left (A*C)).trans hx,?_⟩
  rw [show G*(A*C)*t^3=G*A*t^3*C by ring]
  apply full_mul _ hCF
  intro l hl
  obtain ⟨hl,hl',_⟩ := mem_primeFactors.mp hl
  have liftG (h : l^3∣G) : l^3 ∣ G*A*t^3 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  have liftt (h : l ∣ t) : l^3 ∣ G*A*t^3 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
  rcases hl.dvd_mul.mp hl' with h|h
  · rcases hl.dvd_mul.mp h with h|h
    · exact liftG (hf l (mem_primeFactors.mpr ⟨hl,h,hg.ne'⟩))
    by_cases hdB : l ∣ B
    · have hlU := (heA.dvd_iff hdB).mp h
      rcases hs l hl hdB hlU with hK|⟨rfl,hU⟩
      · exact liftG (absorbs hg hf he l hl hK (fun e =>
          Nat.not_coprime_of_dvd_of_dvd hl.one_lt hlU e hc))
      have hA3 : 2^3 ∣ A := (heA.dvd_iff h8).mpr hU
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA3 _) _
    exact liftt (dvd_trans (in_out hl ha h hdB) hdt)
  exact liftt (hl.dvd_of_dvd_pow h)

#print axioms cube_new
#print axioms step_three
#print axioms tame_twists
#print axioms mixed_step
#print axioms mixed_lift
#print axioms absorbs
#print axioms mixed_seed
end Erdos1107.Flex.Mixed
