import PrismBlue
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 2200000

variable {n N h r : ℕ} {A : R → Prop}

theorem orbit_det {x z : V} (hp : dot x (p N h) ≠ 0) (hq : dot x (q N h) ≠ 0)
    (s : Poly) (hz : z = rise (L h) (T N h-X) x + s • x) : det x z ≠ 0 := by
  intro he
  have hv : dot x (p N h)*dot z (q N h) - dot x (q N h)*dot z (p N h) = 0 := by
    unfold det at he
    unfold dot
    linear_combination ((p N h).1 * (q N h).2 - (p N h).2 * (q N h).1)*he
  rw [hz,dot_add,dot_add,dot_smul,dot_smul,response (p_mode N h),response (q_mode N h)] at hv
  apply no_log hq hp (f:=X) (by simp)
  linear_combination hv

def flat (A : R → Prop) (x : R) := A x ∧ e x=0 ∧ u x=0 ∧ v x=0
def F₀ (N h : ℕ) (x : R) : R :=
  (rise (L h) (T N h-X) (a x),rise (L (h+1)) (X-T N h) (j x),0,0,0)

theorem flat_step {x : R} (hx : flat A x) : F n N h x = F₀ N h x := by
  unfold F F₀
  rw [hx.2.1,hx.2.2.1,hx.2.2.2]
  simp only [rise_zero,smul_zero,add_zero,sub_zero]

theorem flat_stable (hs : Stable (F n N h) A) : Stable (F₀ N h) (flat A) where
  step := by
    intro x hx
    have hy := hs.step hx.1
    rw [flat_step hx] at hy
    exact ⟨hy,rfl,rfl,rfl⟩
  scale := by
    rintro x ⟨hx,h1,h2,h3⟩ d
    exact ⟨hs.scale hx d,by rw [map_smul,h1,smul_zero],by rw [map_smul,h2,smul_zero],
      by rw [map_smul,h3,smul_zero]⟩
  add := by
    rintro x y ⟨hx,h1,h2,h3⟩ ⟨hy,g1,g2,g3⟩
    exact ⟨hs.add hx hy,by rw [map_add,h1,g1,add_zero],by rw [map_add,h2,g2,add_zero],
      by rw [map_add,h3,g3,add_zero]⟩
  sub := by
    rintro x y ⟨hx,h1,h2,h3⟩ ⟨hy,g1,g2,g3⟩
    exact ⟨hs.sub hx hy,by rw [map_sub,h1,g1,sub_zero],by rw [map_sub,h2,g2,sub_zero],
      by rw [map_sub,h3,g3,sub_zero]⟩

theorem a_flat (hs : Stable (F₀ N h) (flat A)) (ha : Sat A)
    {x : R} (hx : flat A x) (hj : j x=0) (hp : dot (a x) (p N h) ≠ 0)
    (hq : dot (a x) (q N h) ≠ 0) : Glow A := by
  let y := F₀ N h x
  have hy : flat A y := hs.step hx
  have hj' : j y=0 := by
    change rise (L (h+1)) (X-T N h) (j x)=0
    rw [hj,rise_zero]
  have hd : det (a x) (a y) ≠ 0 := orbit_det hp hq 0 (by rw [zero_smul,add_zero];rfl)
  let t : V := (1,0)
  let z : R := (t,0,0,0,0)
  let b := det t (a y)
  let d := det (a x) t
  have hm := hs.add (hs.scale hx b) (hs.scale hy d)
  have he : b • x+d • y = det (a x) (a y) • z := by
    apply row_ext
    · rw [map_add,map_smul,map_smul,map_smul];exact cramer _ _ _
    · rw [map_add,map_smul,map_smul,map_smul,hj,hj',show j z=0 from rfl];simp
    · rw [map_add,map_smul,map_smul,map_smul,hx.2.1,hy.2.1,show e z=0 from rfl];simp
    · rw [map_add,map_smul,map_smul,map_smul,hx.2.2.1,hy.2.2.1,show u z=0 from rfl];simp
    · rw [map_add,map_smul,map_smul,map_smul,hx.2.2.2,hy.2.2.2,show v z=0 from rfl];simp
  rw [he] at hm
  refine ⟨z,ha hd hm.1,?_⟩
  change eval 0 ((1:Poly)+0+0+0) ≠ 0
  simp

end
#print axioms a_flat
end E68.Prism
