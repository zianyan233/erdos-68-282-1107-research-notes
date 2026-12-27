import PrismBessel
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {U : Type} [AddCommGroup U] [Module Poly U]
variable {F : U → U} {s t u : Poly}

structure Stable (F : U → U) (A : U → Prop) : Prop where
  step : ∀ {x}, A x → A (F x)
  scale : ∀ {x}, A x → ∀ d : Poly, A (d • x)
  add : ∀ {x y}, A x → A y → A (x+y)
  sub : ∀ {x y}, A x → A y → A (x-y)

def Cut (F : U → U) (s : Poly) (f : U →ₗ[Poly] Poly) :=
  ∀ x, f (F x) = D (f x) + s * f x
def Duo (F : U → U) (s : Poly) (f : U →ₗ[Poly] V) :=
  ∀ x, f (F x) = osc s (f x)
def kill (F : U → U) (f : U →ₗ[Poly] Poly) (x : U) :=
  f x • F x - f (F x) • x

theorem Stable.mask {A : U → Prop} (h : Stable F A) {f : U →ₗ[Poly] Poly}
    (he : Cut F s f) : Stable F (fun x => A x ∧ f x = 0) where
  step := by
    rintro x ⟨hx,hz⟩
    exact ⟨h.step hx,by simp [he x,hz,D]⟩
  scale := by
    rintro x ⟨hx,hz⟩ d
    exact ⟨h.scale hx d,by rw [map_smul,hz,smul_zero]⟩
  add := by
    rintro x y ⟨hx,hz⟩ ⟨hy,hw⟩
    exact ⟨h.add hx hy,by rw [map_add,hz,hw,add_zero]⟩
  sub := by
    rintro x y ⟨hx,hz⟩ ⟨hy,hw⟩
    exact ⟨h.sub hx hy,by rw [map_sub,hz,hw,sub_zero]⟩

theorem Stable.kill {A : U → Prop} (h : Stable F A) (f : U →ₗ[Poly] Poly)
    {x : U} (hx : A x) : A (kill F f x) ∧ f (kill F f x) = 0 := by
  constructor
  · exact h.sub (h.scale (h.step hx) (f x)) (h.scale hx (f (F x)))
  · unfold E68.Prism.kill
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

theorem survive {f g : U →ₗ[Poly] Poly} (hf : Cut F s f) (hg : Cut F t g)
    (hd : (s-t).natDegree ≠ 0) {x : U} (hx : f x ≠ 0) (hy : g x ≠ 0) :
    g (kill F f x) ≠ 0 := by
  intro h
  simp only [kill,map_sub,map_smul,smul_eq_mul,hf x,hg x] at h
  apply no_log hy hx hd
  linear_combination h

theorem Stable.single {A : U → Prop} (h : Stable F A) {f g : U →ₗ[Poly] Poly}
    (hf : Cut F s f) (hg : Cut F t g) (hd : (s-t).natDegree ≠ 0)
    {x : U} (hx : A x) (hy : g x ≠ 0) : ∃ y, (A y ∧ f y=0) ∧ g y≠0 := by
  by_cases hz : f x = 0
  · exact ⟨x,⟨hx,hz⟩,hy⟩
  exact ⟨_,h.kill f hx,survive hf hg hd hz hy⟩

theorem twin_survive {f : U →ₗ[Poly] Poly} {g : U →ₗ[Poly] V} (hg : Duo F t g)
    {x : U} (hx : f x ≠ 0) (hy : g x ≠ 0) : g (kill F f x) ≠ 0 := by
  intro h
  have he := congrArg (det (g x)) h
  simp only [kill,map_sub,map_smul,hg x,det,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,smul_eq_mul] at he
  apply mul_ne_zero hx (pulse hy t)
  unfold det
  linear_combination he

theorem Stable.dual {A : U → Prop} (h : Stable F A) (f : U →ₗ[Poly] Poly)
    {g k : U →ₗ[Poly] V} (hg : Duo F t g) (hk : Duo F u k)
    {x : U} (hx : A x) (hy : g x ≠ 0) (hw : k x ≠ 0) :
    ∃ y, (A y ∧ f y=0) ∧ g y≠0 ∧ k y≠0 := by
  by_cases hz : f x = 0
  · exact ⟨x,⟨hx,hz⟩,hy,hw⟩
  exact ⟨_,h.kill f hx,twin_survive hg hz hy,twin_survive hk hz hw⟩

end
#print axioms Stable.single
#print axioms Stable.dual
end E68.Prism
