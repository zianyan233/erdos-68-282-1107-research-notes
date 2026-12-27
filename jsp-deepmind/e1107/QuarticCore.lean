import TemplateCore
/-! R5 四个长项的加权单位提升与 CRT。 -/
namespace Erdos1107.Quartic
open Nat Template
set_option maxHeartbeats 800000

def Q (b x y z w : ℕ) : ℕ := x^4 + y^4 + 3^5*z^4 + b^5*w^4
def Hit (b n q : ℕ) : Prop := ∃ x y z w, Q b x y z w ≡ n [MOD q]
def Prim (b p x y z w : ℕ) : Prop :=
  x.Coprime p ∨ y.Coprime p ∨ (3^5*z).Coprime p ∨ (b^5*w).Coprime p

lemma unit_lift {h p n c x T : ℕ} (hp : p.Prime) (hh : 0<h)
    (hs : ∃ s, 4=h*s ∧ s.Coprime p) (hx : (c*x).Coprime p)
    (he : c*x^4+T ≡ n [MOD h^2*p]) (a : ℕ) :
    ∃ y, c*y^4+T ≡ n [MOD p^a] := by
  have e0 (u : ℕ) : c^3*(c*u^4+T)=(c*u)^4+c^3*T := by ring
  have aux (i : ℕ) :
      ∃ u, u.Coprime p ∧ u^4+c^3*T ≡ c^3*n [MOD h^2*(p*p^i)] := by
    induction i with
    | zero =>
      refine ⟨c*x,hx,?_⟩
      rw [pow_zero,mul_one,← e0]
      exact he.mul_left _
    | succ i ih =>
      obtain ⟨u,hu,e⟩ := ih
      rw [_root_.pow_succ p i,←mul_assoc p]
      exact raise_one hp hh (Nat.mul_pos hp.pos (Nat.pow_pos hp.pos))
        (dvd_mul_right _ _) hu hs e
  obtain ⟨u,_,e⟩ := aux a
  have hc : c.Coprime (p^a) := (Nat.coprime_mul_iff_left.mp hx).1.pow_right _
  obtain ⟨y,hy⟩ := solve_linear hc u
  refine ⟨y,ModEq.cancel_left_of_coprime (hc.pow_left 3).symm ?_⟩
  rw [e0]
  exact ((hy.pow 4).add_right _).trans (e.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))

lemma strong_lift {h p n b x y z w : ℕ} (hp : p.Prime) (hh : 0<h)
    (hs : ∃ s, 4=h*s ∧ s.Coprime p)
    (hx : Prim b p x y z w) (he : Q b x y z w ≡ n [MOD h^2*p]) (a : ℕ) :
    Hit b n (p^a) := by
  unfold Q at he
  rcases hx with hx|hy|hz|hw
  · have e : 1*x^4+(y^4+3^5*z^4+b^5*w^4) ≡ n [MOD h^2*p] := by
      simpa only [one_mul,add_assoc] using he
    obtain ⟨t,ht⟩ := unit_lift hp hh hs (by simpa using hx : (1*x).Coprime p) e a
    exact ⟨t,y,z,w,by simpa only [Q,one_mul,add_assoc] using ht⟩
  · rw [add_comm (x^4)] at he
    have e : 1*y^4+(x^4+3^5*z^4+b^5*w^4) ≡ n [MOD h^2*p] := by
      simpa only [one_mul,add_assoc] using he
    obtain ⟨t,ht⟩ := unit_lift hp hh hs (by simpa using hy : (1*y).Coprime p) e a
    refine ⟨x,t,z,w,?_⟩
    rw [Q,add_comm (x^4)]
    simpa only [Q,one_mul,add_assoc] using ht
  · rw [add_comm (x^4+y^4),add_assoc] at he
    obtain ⟨t,ht⟩ := unit_lift hp hh hs hz he a
    refine ⟨x,y,t,w,?_⟩
    rw [Q,add_comm (x^4+y^4),add_assoc]
    exact ht
  rw [add_comm] at he
  obtain ⟨t,ht⟩ := unit_lift hp hh hs hw he a
  exact ⟨x,y,z,t,by rw [Q,add_comm];exact ht⟩

lemma prime_lift {p n b x y z w : ℕ} (hp : p.Prime) (hne : p≠2)
    (hx : Prim b p x y z w) (he : Q b x y z w ≡ n [MOD p]) (a : ℕ) :
    Hit b n (p^a) := by
  have co : (4:ℕ).Coprime p :=
    ((coprime_primes prime_two hp).mpr (Ne.symm hne)).pow_left 2
  exact strong_lift (h:=1) hp (by decide) ⟨4,rfl,co⟩ hx (by simpa using he) a

lemma nonzero_lift {p n b : ℕ} (hp : p.Prime) (hne : p≠2) (hn : ¬p∣n)
    (h : Hit b n p) (a : ℕ) : Hit b n (p^a) := by
  obtain ⟨x,y,z,w,e⟩ := h
  refine prime_lift hp hne ?_ e a
  have hu {v : ℕ} (h : ¬v.Coprime p) : p∣v := by
    by_contra hv
    exact h (hp.coprime_iff_not_dvd.mpr hv).symm
  by_contra ha
  simp only [Prim,not_or] at ha
  obtain ⟨hx,hy,hz,hw⟩ := ha
  have f {c u : ℕ} (h : p∣c*u) : p∣c*u^4 := by
    rw [show c*u^4=c*u*u^3 by ring]
    exact dvd_mul_of_dvd_left h _
  exact hn ((e.dvd_iff (dvd_refl p)).mp (dvd_add (dvd_add (dvd_add
    (dvd_pow (hu hx) (by decide)) (dvd_pow (hu hy) (by decide))) (f (hu hz))) (f (hu hw))))

lemma glue {q q' b n : ℕ} (h : q.Coprime q') (e : Hit b n q) (e' : Hit b n q') :
    Hit b n (q*q') := by
  obtain ⟨x,y,z,w,e⟩ := e
  obtain ⟨x',y',z',w',e'⟩ := e'
  obtain ⟨X,hx,hx'⟩ := chineseRemainder h x x'
  obtain ⟨Y,hy,hy'⟩ := chineseRemainder h y y'
  obtain ⟨Z,hz,hz'⟩ := chineseRemainder h z z'
  obtain ⟨W,hw,hw'⟩ := chineseRemainder h w w'
  refine ⟨X,Y,Z,W,(modEq_and_modEq_iff_modEq_mul h).mp ⟨?_,?_⟩⟩
  · exact ((((hx.pow 4).add (hy.pow 4)).add ((hz.pow 4).mul_left _)).add
      ((hw.pow 4).mul_left _)).trans e
  · exact ((((hx'.pow 4).add (hy'.pow 4)).add ((hz'.pow 4).mul_left _)).add
      ((hw'.pow 4).mul_left _)).trans e'

#print axioms strong_lift
#print axioms glue
end Erdos1107.Quartic
