import SmallWronskian

/-! 四次判别式的短微分恒等式。在例外点上需双消失。 -/
namespace Erdos1107.CharacterJet
noncomputable section
open Polynomial

variable {K : Type*} [Field K]

theorem jet {P q g U F : K[X]}
    (hp : derivative P = -1)
    (hf : 2*q*derivative F + derivative q*F = 0)
    (h : g*(F+1) = P*U) :
    ∃ V : K[X], 2*q*g^2*F=P^2*V-P*g^2*derivative q-2*q*g^2 := by
  let V := 2*q*(g*derivative U - derivative g*U)+derivative q*g*U
  have hd := congrArg (derivative (R:=K)) h
  rw [derivative_mul,derivative_mul,hp,map_add,derivative_one] at hd
  have hl : 2*q*g*U+g^2*derivative q=P*V := by
    unfold V
    linear_combination 2*q*g*hd - g^2*hf + (g*derivative q-2*q*derivative g)*h
  refine ⟨V,?_⟩
  linear_combination 2*q*g*h + P*hl

def lower (q G V : K[X]) : K[X] :=
  G*(G*((derivative q)^2-2*q*derivative (derivative q))-4*q*V)

def upper (q G V : K[X]) : K[X] :=
  2*q*G*derivative V-(derivative q*G+2*q*derivative G)*V

theorem separate {P q G V F : K[X]} (hn : P ≠ 0)
    (hp : derivative P = -1)
    (hf : 2*q*derivative F + derivative q*F = 0)
    (h : 2*q*G*F=P^2*V-P*G*derivative q-2*q*G) :
    P*upper q G V + lower q G V = 0 := by
  have hd := congrArg (derivative (R:=K)) h
  rw [sq] at hd
  simp only [map_sub,derivative_mul,derivative_ofNat,hp] at hd
  apply mul_left_cancel₀ hn
  unfold upper lower
  linear_combination -2*q*G*hd + (derivative q*G+2*q*derivative G)*h + 2*q*G^2*hf

theorem ode {q G V : K[X]} (h : upper q G V = 0) :
    derivative (q*G^2) * V^2 = q*G^2*derivative (V^2) := by
  simp only [sq,derivative_mul]
  unfold upper at h
  linear_combination -G*V*h

theorem bound {q G V : K[X]} (h : q.natDegree=4)
    (hv : V.natDegree ≤ G.natDegree + 2) :
    (lower q G V).natDegree ≤ 2*G.natDegree+6 := by
  have h1 := natDegree_derivative_le q
  have h2 := natDegree_derivative_le (derivative q)
  have ha : ((derivative q)^2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have hb : (2*q*derivative (derivative q)).natDegree ≤ 6 := by
    refine natDegree_mul_le.trans (add_le_add natDegree_mul_le le_rfl |>.trans ?_)
    rw [natDegree_ofNat]
    omega
  have hc : (G*((derivative q)^2-2*q*derivative (derivative q))).natDegree ≤
      G.natDegree+6 :=
    natDegree_mul_le.trans (add_le_add le_rfl ((natDegree_sub_le ..).trans (max_le ha hb)))
  have hd : (4*q*V).natDegree ≤ G.natDegree+6 := by
    refine natDegree_mul_le.trans (add_le_add natDegree_mul_le hv |>.trans ?_)
    rw [natDegree_ofNat]
    omega
  unfold lower
  exact natDegree_mul_le.trans (add_le_add le_rfl
    ((natDegree_sub_le ..).trans (max_le hc hd)) |>.trans (by omega))

#print axioms jet
#print axioms separate
#print axioms ode
#print axioms bound
end
end Erdos1107.CharacterJet
