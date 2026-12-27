import QuadCertificate

/-! m=41，r=4：单个系数 m 无五项表示，但所有充分大的 H 都有 mH⁵ 的表示。 -/
namespace Erdos1107.Quadrature.Example
open Nat Filter

def B : ℕ := 96933265107875901138352182546282000
def w₁ : Row := ⟨5948177631619657569853429383521850000,
  16155544184645983523058697091047000,41⟩
def w₂ : Row := ⟨31277803780127055394685809407040000,
  181749872077267314634410342274278750,41⟩
def w₃ : Row := ⟨3330527570373171987830562169538920000,
  24233316276968975284588045636570500,41⟩
def w₄ : Row := ⟨10561336341341603120283520059520000000,
  73911614644755374617993539191540025,41⟩

lemma pack {w : Row} (x y z s : ℕ) (hd : w.d=x^4*y^5*z^6*s^7)
    (hp : 0<w.d) (hb : 0<w.b) (hw : w.w=41) : w.good 4 41 := by
  refine ⟨hp,hb,?_,fun _ _ h => hw.symm ▸ h⟩
  rw [hd]
  exact full_mul (full_mul (full_mul (full_pow _ _)
    (full_of_le_full _ _ (by decide : 4 ≤ 5) (full_pow _ _)))
    (full_of_le_full _ _ (by decide : 4 ≤ 6) (full_pow _ _)))
    (full_of_le_full _ _ (by decide : 4 ≤ 7) (full_pow _ _))

def c : Cert 4 41 where
  B := B
  Q := 41
  L := [w₁,w₂,w₃,w₄]
  hq := by decide
  hc := by decide
  hm := dvd_refl _
  hl := by decide
  good := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact pack 30954 5785 1 1 (by decide) (by decide) (by decide) rfl
    · exact pack 775190 154 1 1 (by decide) (by decide) (by decide) rfl
    · exact pack 455 65593 2 1 (by decide) (by decide) (by decide) rfl
    · exact pack 1836604 26 1 5 (by decide) (by decide) (by decide) rfl
  eqn := by
    intro t u
    simp only [sumRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Row.eval,w₁,w₂,w₃,w₄,B]
    ring

theorem any_root {H : ℕ}
    (h : 31734199838139057201830436983489209857503803002000 < H) :
    SumOfRPowerful 4 (41*H^5) := c.original h

theorem all_large : ∀ᶠ H in atTop, SumOfRPowerful 4 (41*H^5) := c.eventually

#print axioms pack
#print axioms c
#print axioms any_root
#print axioms all_large
end Erdos1107.Quadrature.Example
