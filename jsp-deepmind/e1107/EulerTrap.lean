import CharacterJet

/-! p>4 deg(g)+6，有 g 以外取 Euler 值 −1 的四次式必为常数乘平方。 -/
namespace Erdos1107.CharacterJet
open Polynomial Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p

theorem vanish (A : k[X]) (h : ∀ x : k, A.eval x = 0) :
    (X^p-X : k[X]) ∣ A := by
  let P : k[X] := X^p-X
  have hp : P.natDegree=p := natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt
  refine EuclideanDomain.mod_eq_zero.mp ?_
  change A % P = 0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α:=k))
  · intro x
    have hx := congrArg (eval x) (EuclideanDomain.mod_add_div A P)
    simpa [P,eval_add,eval_mul,ZMod.pow_card,h] using hx
  · rw [ZMod.card]
    exact (natDegree_mod_lt _ (show P.natDegree ≠ 0 by
      rw [hp]; exact (Fact.out : p.Prime).ne_zero)).trans_eq hp

theorem power_ode (q : k[X]) (n : ℕ) (he : p=2*n+1) :
    2*q*derivative (q^n)+derivative q*q^n=0 := by
  have h : 2*C (n:k)+1 = (0:k[X]) := by
    have h1 : (2 : k)*n+1=0 := by
      calc
        _ = ((2*n+1 : ℕ):k) := by push_cast; rfl
        _ = 0 := by rw [← he,ZMod.natCast_self]
    simpa only [map_add,map_mul,map_ofNat,map_one,map_zero] using
      congrArg (C : k →+* k[X]) h1
  have hn : 0 < n := by have := (Fact.out : p.Prime).one_lt; omega
  rw [derivative_pow]
  have hq : q^n = q*q^(n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hn]
  rw [hq]
  linear_combination q*q^(n-1)*derivative q*h

theorem high_degree {q G F V P : k[X]} {n : ℕ}
    (hq : q.natDegree=4) (hg : G ≠ 0) (hF : F.natDegree=4*n)
    (hP : P.natDegree=p) (hp : p=2*n+1)
    (hh : 2*q*G*F=P^2*V-P*G*derivative q-2*q*G) :
    V ≠ 0 ∧ V.natDegree=G.natDegree+2 := by
  have ht := (Fact.out : p.Prime).one_lt
  have hd : (2:k) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff k p]
    exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have ht' : (2:k[X]) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (C : k →+* k[X]) C_injective).mpr hd
  have hqn : q ≠ 0 := fun h => by simp [h] at hq
  have hn : F ≠ 0 := fun h => by rw [h,natDegree_zero] at hF; omega
  have hpn : P ≠ 0 := fun h => by rw [h,natDegree_zero] at hP; omega
  have ha : (2*q*G).natDegree=4+G.natDegree := by
    rw [natDegree_mul (mul_ne_zero ht' hqn) hg,natDegree_mul ht' hqn,natDegree_ofNat,hq,zero_add]
  have hb : (2*q*G*F).natDegree=4+G.natDegree+4*n := by
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero ht' hqn) hg) hn,ha,hF]
  have hc : (P*G*derivative q).natDegree ≤ p+G.natDegree+3 := by
    apply natDegree_mul_le.trans
    rw [natDegree_mul hpn hg,hP]
    exact Nat.add_le_add_left ((natDegree_derivative_le _).trans (by omega)) _
  have hl : (P^2*V).natDegree=4+G.natDegree+4*n := by
    have he : P^2*V=(2*q*G*F)+(P*G*derivative q+2*q*G) := by linear_combination -hh
    rw [he,natDegree_add_eq_left_of_natDegree_lt _]
    · exact hb
    · refine (natDegree_add_le ..).trans_lt ?_
      omega
  have hv : V ≠ 0 := fun h => by rw [h,mul_zero,natDegree_zero] at hl; omega
  rw [natDegree_mul (pow_ne_zero _ hpn) hv,natDegree_pow,hP] at hl
  exact ⟨hv,by omega⟩

theorem square_of_rare {q g : k[X]} (hq : q.natDegree=4) (hg : g ≠ 0)
    (hp : 4*g.natDegree+6 < p)
    (h : ∀ x : k, (g*(q^(p/2)+1)).eval x = 0) :
    ∃ c : k, c ≠ 0 ∧ ∃ w : k[X], q=C c * w^2 := by
  let P : k[X] := X^p-X
  have hP : P.natDegree=p := natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt
  have hP0 : P ≠ 0 := X_pow_sub_X_ne_zero (Fact.out : p.Prime).one_lt
  have hP1 : derivative P= -1 := by
    simp [P,derivative_X_pow]
  have he : p=2*(p/2)+1 := by
    obtain ⟨n,hn⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  obtain ⟨U,hU⟩ := vanish _ h
  have hf := power_ode q (p/2) he
  obtain ⟨V,hV⟩ := jet hP1 hf hU
  have hg' := pow_ne_zero 2 hg
  obtain ⟨hv,hd⟩ := high_degree hq hg' (by rw [natDegree_pow,hq,mul_comm])
    hP he hV
  have hu : upper q (g^2) V = 0 := by
    have hl := separate hP0 hP1 hf hV
    have hb := bound hq hd.le
    rw [natDegree_pow] at hb
    by_contra hn
    have hc : P ∣ lower q (g^2) V :=
      ⟨-upper q (g^2) V, by linear_combination hl⟩
    have hx : lower q (g^2) V ≠ 0 := fun hx =>
      mul_ne_zero hP0 hn (by rwa [hx,add_zero] at hl)
    have := natDegree_le_of_dvd hc hx
    omega
  have hqn : q ≠ 0 := fun h => by simp [h] at hq
  rw [natDegree_pow] at hd
  obtain ⟨c,hc,hqv⟩ := SmallWronskian.proportional (p:=p)
    (mul_ne_zero hqn (pow_ne_zero 2 hg')) (pow_ne_zero 2 hv)
    (by rw [natDegree_mul hqn (pow_ne_zero _ hg'),hq,natDegree_pow,natDegree_pow]; omega)
    (by rw [natDegree_pow]; omega) (ode hu)
  exact ⟨c,hc,SmallWronskian.rational_square hg' hqv⟩

#print axioms vanish
#print axioms power_ode
#print axioms high_degree
#print axioms square_of_rare
end
end Erdos1107.CharacterJet
