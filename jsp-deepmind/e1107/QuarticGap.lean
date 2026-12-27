import Binary
/-! 单个任意四元 r-full 系数型模 16 不可能满射。 -/
namespace Erdos1107.Quartic
open Nat
set_option maxHeartbeats 800000

private lemma orient {A : ℕ} (h : Full 4 A) :
    ∃ s b : ℕ, b%4=1 ∧ ∀ x : ℕ, ∃ t : ℕ, t≤1 ∧ A*x^4+s ≡ b*t [MOD 16] := by
  let a := A%16
  have ha : a=0 ∨ a%2=1 := binary_full_res 0 A h
  have hb : a<16 := Nat.mod_lt _ (by decide)
  have hx (x : ℕ) : A*x^4 ≡ a*(x%2) [MOD 16] :=
    ((mod_modEq A 16).symm.mul (binary_res 0 x))
  by_cases hz : a=0
  · refine ⟨0,1,rfl,fun x => ⟨0,by decide,?_⟩⟩
    simpa only [hz,zero_mul,add_zero,mul_zero] using hx x
  by_cases hg : a%4=1
  · exact ⟨0,a,hg,fun x => ⟨x%2,by omega,by rw [add_zero];exact hx x⟩⟩
  refine ⟨16-a,16-a,by omega,fun x => ?_⟩
  rcases mod_two_eq_zero_or_one x with e|e
  · refine ⟨1,le_refl _,ModEq.trans ((hx x).add_right _) ?_⟩
    rw [e,mul_zero,zero_add,mul_one]
  · refine ⟨0,by decide,ModEq.trans ((hx x).add_right _) ?_⟩
    rw [e,mul_one,mul_zero,show a+(16-a)=16 by omega]
    decide

theorem single_impossible {A B C D : ℕ}
    (hA : Full 4 A) (hB : Full 4 B) (hC : Full 4 C) (hD : Full 4 D) :
    ∃ n : ℕ, n<16 ∧ ∀ x y z w : ℕ, ¬ A*x^4+B*y^4+C*z^4+D*w^4 ≡ n [MOD 16] := by
  obtain ⟨s,a,ha,fa⟩ := orient hA
  obtain ⟨t,b,hb,fb⟩ := orient hB
  obtain ⟨u,c,hc,fc⟩ := orient hC
  obtain ⟨v,d,hd,fd⟩ := orient hD
  let k := if (a+b+c+d)%16=4 then 8 else 4
  have hk : k%4=0 ∧ k%16≠0 ∧ (a+b+c+d)%16≠k%16 := by
    dsimp [k]
    split <;> omega
  obtain ⟨m,hm⟩ := mod_compl (by decide : 0<16) (s+t+u+v) k
  refine ⟨m%16,mod_lt _ (by decide),?_⟩
  intro x y z w e
  obtain ⟨i,hi,ei⟩ := fa x
  obtain ⟨j,hj,ej⟩ := fb y
  obtain ⟨l,hl,el⟩ := fc z
  obtain ⟨o,ho,eo⟩ := fd w
  have eq : a*i+b*j+c*l+d*o ≡ k [MOD 16] := by
    apply ((((ei.add ej).add el).add eo).symm).trans
    rw [show A*x^4+s+(B*y^4+t)+(C*z^4+u)+(D*w^4+v) =
       s+t+u+v+(A*x^4+B*y^4+C*z^4+D*w^4) by ring]
    exact (((e.trans (mod_modEq m 16)).add_left _).trans hm)
  have f {a : ℕ} (h : a%4=1) : a ≡ 1 [MOD 4] := h
  have e4 : i+j+l+o ≡ k [MOD 4] := by
    have h := ((((f ha).mul_right i).add ((f hb).mul_right j)).add
      ((f hc).mul_right l)).add ((f hd).mul_right o)
    simpa only [one_mul] using h.symm.trans (eq.of_dvd (by decide : 4∣16))
  change (i+j+l+o)%4=k%4 at e4
  have ha' : i+j+l+o=0 ∨ i+j+l+o=4 := by omega
  rcases ha' with h|h
  · rw [show i=0 by omega,show j=0 by omega,show l=0 by omega,show o=0 by omega,
      mul_zero,mul_zero,mul_zero,mul_zero,zero_add,zero_add,zero_add] at eq
    exact hk.2.1 eq.symm
  · rw [show i=1 by omega,show j=1 by omega,show l=1 by omega,show o=1 by omega,
      mul_one,mul_one,mul_one,mul_one] at eq
    exact hk.2.2 eq

#print axioms single_impossible
end Erdos1107.Quartic
