import PrismRed
import PrismRose
import PrismDegree
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {n N h r : ℕ} {A : R → Prop}

theorem prism (hs : Stable (F n N h) A) (ha : Sat A)
    (hr : 3*r+3<h) (hr' : 3*r+3<N) (hn : 2*r+1<n)
    {x : R} (hx : A x) (hl : low r x) (hz : x ≠ 0) : Glow A := by
  by_cases hb : u x ≠ 0 ∨ v x ≠ 0
  · obtain ⟨hp,hq⟩ := twin_hit (N:=N) (h:=h) hl hb (by omega) (by omega)
    exact blue_glow hs ha (by omega) hx hp hq
  push Not at hb
  obtain ⟨hu,hv⟩ := hb
  by_cases he : e x=0
  · exact flat_glow hs ha (by omega) (by omega) ⟨hx,he,hu,hv⟩ hl hz
  have hd : det (e x) (e (F n N h x)) ≠ 0 :=
    orbit_det (p_hit (N:=N) (h:=h) (by omega) hl.2.2.1 he)
      (q_hit (by omega) hl.2.2.1 he) (X-c n) (e_F n N h x)
  have ht : tri (F n N h) e x ≠ 0 := by
    intro hz'
    have hl' := hl.2.2.1.det_le (hl.step n N h).2.2.1
    have hn' := red_order (by omega) hu hv hd hz'
    omega
  have h₁ := u_F n N h hu hv
  have h₂ := u_F n N h h₁.1 h₁.2
  have he' : flat A (tri (F n N h) e x) := by
    refine ⟨hs.tri_mem e hx,tri_zero _ _ _,?_,?_⟩ <;>
      simp [tri,map_smul,h₂.1,h₂.2,h₁.1,h₁.2,hu,hv]
  exact flat_glow hs ha hr hr' he' (hl.tri_le n N h) ht

end
#print axioms prism
end E68.Prism
