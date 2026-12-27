import PrismPack
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {n N h r l : ℕ} {G : Fin 10 → Series}
def init (G : Fin 10 → Series) := ∀ x, PowerSeries.coeff 0 (jet G (pack x)) = light x

theorem detects (hr : 3*r+3<h) (hr' : 3*r+3<N) (hn : 2*r+1<n) (hi : init G) :
    Conn.detects (system n N h) r G := by
  intro A hF hA hS hM hs P hP hp hne
  let B : R → Prop := fun x => A (pack x)
  have hB : Stable (F n N h) B :=
    { step := fun {x} hx => hF (pack x) hx
      scale := by intro x hx b;unfold B;rw [map_smul];exact hM _ hx b
      add := by intro x y hx hy;unfold B;rw [map_add];exact hA _ _ hx hy
      sub := by intro x y hx hy;unfold B;rw [map_sub];exact hS _ _ hx hy }
  have hsat : Sat B := by
    intro x b hb hx
    unfold B at hx
    rw [map_smul] at hx
    exact hs _ b hb hx
  have hbp : B (back P) := by unfold B;rw [pack_back];exact hP
  have hb : back P ≠ 0 := fun he => hne (by rw [←pack_back P,he,map_zero])
  obtain ⟨x,hx,hq⟩ := prism hB hsat hr hr' hn hbp (back_low hp) hb
  exact ⟨pack x,hx,by rw [hi x];exact hq⟩

theorem rank10 (hr : 3*r+3<h) (hr' : 3*r+3<N) (hn : 2*r+1<n) (hi : init G)
    (hg : Conn.solves (system n N h) G) {P : Ten}
    (hp : ∀ i, (P i).natDegree ≤ r) (hne : P ≠ 0) (hq : quiet (jet G P) l)
    (hv : 9*r+36<l) : Conn.full (system n N h) P 10 := by
  have hc := double_cost r 9
  exact Conn.multiplicity (r:=9) hg hp (detects hr hr' hn hi) hne hq (by omega)

theorem eval10 (hr : 3*r+3<h) (hr' : 3*r+3<N) (hn : 2*r+1<n) (hi : init G)
    (hg : Conn.solves (system n N h) G) (h₀ : PowerSeries.coeff 0 (G 0) ≠ 0)
    {P : Ten} (hp : ∀ i, (P i).natDegree ≤ r) (hne : P ≠ 0)
    (hq : quiet (jet G P) l) (hv : 9*r+36<l)
    {w : Fin 10 → ℚ} (hw : ∀ i < 10+(10*r+45-l),
       test w (Conn.tower (system n N h) P i) = 0) : w=0 := by
  have hc : cost r 10 = 10*r+45 := by have hx := double_cost r 10;omega
  rw [←hc] at hw
  exact Conn.span_test (Fintype.card_fin 10) hg 0 h₀ hp hq (rank10 hr hr' hn hi hg hp hne hq hv) hw

end
#print axioms rank10
#print axioms eval10
end E68.Prism
