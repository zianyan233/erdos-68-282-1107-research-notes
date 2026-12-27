import PrismCore
import PrismSpan
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1700000

abbrev Ten := Row (Fin 10)
def pack : R →ₗ[Poly] Ten where
  toFun x := ![(a x).1,(a x).2,(j x).1,(j x).2,(e x).1,(e x).2,(u x).1,(u x).2,(v x).1,(v x).2]
  map_add' := by intro x y;funext i;fin_cases i <;> rfl
  map_smul' := by intro b x;funext i;fin_cases i <;> rfl

def back : Ten →ₗ[Poly] R where
  toFun y := ((y 0,y 1),(y 2,y 3),(y 4,y 5),(y 6,y 7),(y 8,y 9))
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem pack_back (y : Ten) : pack (back y) = y := by funext i;fin_cases i <;> rfl
theorem back_pack (x : R) : back (pack x) = x := rfl
theorem back_low {r : ℕ} {y : Ten} (hy : ∀ i, (y i).natDegree ≤ r) : low r (back y) :=
  ⟨⟨hy 0,hy 1⟩,⟨hy 2,hy 3⟩,⟨hy 4,hy 5⟩,⟨hy 6,hy 7⟩,⟨hy 8,hy 9⟩⟩
theorem pack_deg {r : ℕ} {x : R} (hx : low r x) : ∀ i, (pack x i).natDegree ≤ r := by
  rcases hx with ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩,⟨h₄,h₅⟩,⟨h₆,h₇⟩,⟨h₈,h₉⟩⟩
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇
  · exact h₈
  · exact h₉

theorem F_add (n N h : ℕ) (x y : R) : F n N h (x+y) = F n N h x + F n N h y := by
  simp only [F,map_add,rise_add,smul_add,Prod.mk_add_mk,Prod.mk.injEq]
  refine ⟨?_,trivial,?_,?_,?_⟩ <;> abel

theorem F_scale (n N h : ℕ) (x : R) (b : Poly) :
    F n N h (b • x) = D b • x + b • F n N h x := by
  have ht : x = (a x,j x,e x,u x,v x) := rfl
  conv => rhs;lhs;rhs;rw [ht]
  simp only [F,map_smul,rise_smul,Prod.smul_mk,Prod.mk_add_mk,Prod.mk.injEq]
  refine ⟨?_,trivial,?_,?_,?_⟩ <;> module

def system (n N h : ℕ) : Conn.Conn (Fin 10) where
  op :=
    { toFun y := pack (F n N h (back y))
      map_zero' := by
        rw [map_zero];simp [F,rise_zero];exact map_zero pack
      map_add' := by intros;rw [map_add,F_add,map_add] }
  scale := by
    intro Q d
    change pack (F n N h (back (d • Q))) = D d • Q + d • pack (F n N h (back Q))
    rw [map_smul,F_scale,map_add,map_smul,map_smul,pack_back]
  deg := by intro Q r hQ;exact pack_deg ((back_low hQ).step n N h)

theorem system_pack (n N h : ℕ) (x : R) :
    Conn.flow (system n N h) (pack x) = pack (F n N h x) := rfl

end
#print axioms F_scale
#print axioms system
end E68.Prism
