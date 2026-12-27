import PrismFilter
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1800000

theorem osc_trace (u v : V) (s : Poly) :
    det (osc s u) v + det u (osc s v) = D (det u v)+(2*s-1)*det u v := by
  simp only [det,osc,Dsub,Dmul]
  ring

theorem cramer (u v y : V) :
    det y v • u + det u y • v = det u v • y := by
  apply Prod.ext <;> simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> ring

theorem triple (u v w : V) :
    det u v • w - det u w • v + det v w • u = 0 := by
  apply Prod.ext <;> simp only [det,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero] <;> ring

variable {U : Type} [AddCommGroup U] [Module Poly U]
variable {F : U → U} {s t : Poly} {A : U → Prop}
variable {g k : U →ₗ[Poly] V}

def tri (F : U → U) (g : U →ₗ[Poly] V) (x : U) : U :=
  det (g x) (g (F x)) • F (F x) -
  det (g x) (g (F (F x))) • F x + det (g (F x)) (g (F (F x))) • x

theorem tri_zero (F : U → U) (g : U →ₗ[Poly] V) (x : U) : g (tri F g x) = 0 := by
  simp only [tri,map_add,map_sub,map_smul]
  exact triple _ _ _

theorem Stable.tri_mem (h : Stable F A) (g : U →ₗ[Poly] V) {x : U} (hx : A x) :
    A (tri F g x) := by
  unfold tri
  exact h.add (h.sub (h.scale (h.step (h.step hx)) _) (h.scale (h.step hx) _))
    (h.scale hx _)

theorem duo_trace (hg : Duo F s g) (x : U) :
    det (g x) (g (F (F x))) = D (det (g x) (g (F x)))+(2*s-1)*det (g x) (g (F x)) := by
  have e := osc_trace (g x) (g (F x)) s
  rw [←hg (F x),←hg x] at e
  simpa only [det,mul_comm (g (F x)).2 (g (F x)).1,sub_self,zero_add] using e

theorem duo_miss (hg : Duo F s g) (hk : Duo F t k)
    (hd : (2*(s-t)).natDegree ≠ 0) {x : U} (hy : g x ≠ 0) (hw : k x ≠ 0) :
    k (tri F g x) ≠ 0 := by
  intro h
  have e : det (g x) (g (F x)) * det (k x) (k (F (F x))) -
      det (g x) (g (F (F x))) * det (k x) (k (F x)) = 0 := by
    have eq := congrArg (det (k x)) h
    simp only [tri,map_add,map_sub,map_smul,det,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero] at eq
    unfold det
    linear_combination eq
  rw [duo_trace hg,duo_trace hk] at e
  have gy : det (g x) (g (F x)) ≠ 0 := by rw [hg]; exact pulse hy s
  have kw : det (k x) (k (F x)) ≠ 0 := by rw [hk]; exact pulse hw t
  apply no_log kw gy hd
  linear_combination e

theorem Stable.span (h : Stable F A) (hg : Duo F s g) (hk : Duo F t k)
    {x : U} (hx : A x) (hy : g x ≠ 0) (hw : k x = 0) (y : V) :
    ∃ z : U, A z ∧ k z = 0 ∧ ∃ c : Poly, c ≠ 0 ∧ g z = c • y := by
  let a := det y (g (F x))
  let b := det (g x) y
  have hz : k (F x) = 0 := by rw [hk x,hw];simp [osc,D]
  refine ⟨_,h.add (h.scale hx a) (h.scale (h.step hx) b),?_,det (g x) (g (F x)),?_,?_⟩
  · rw [map_add,map_smul,map_smul,hw,hz,smul_zero,smul_zero,add_zero]
  · rw [hg];exact pulse hy s
  · rw [map_add,map_smul,map_smul];exact cramer _ _ _

theorem Stable.both (h : Stable F A) (hg : Duo F s g) (hk : Duo F t k)
    (hd : (2*(s-t)).natDegree ≠ 0) {x : U} (hx : A x) (hy : g x ≠ 0) (hw : k x ≠ 0)
    (y w : V) : ∃ z : U, A z ∧ ∃ c : Poly, c ≠ 0 ∧ g z = c • y ∧ k z = c • w := by
  have hd' : (2*(t-s)).natDegree ≠ 0 := by
    rw [show 2*(t-s) = -(2*(s-t)) by ring,natDegree_neg]
    exact hd
  obtain ⟨u,hu,ku,a,ha,gu⟩ := h.span hg hk (h.tri_mem k hx)
    (duo_miss hk hg hd' hw hy) (tri_zero _ _ _) y
  obtain ⟨v,hv,gv,b,hb,kv⟩ := h.span hk hg (h.tri_mem g hx)
    (duo_miss hg hk hd hy hw) (tri_zero _ _ _) w
  refine ⟨_,h.add (h.scale hu b) (h.scale hv a),a*b,mul_ne_zero ha hb,?_,?_⟩
  · rw [map_add,map_smul,map_smul,gu,gv,smul_zero,add_zero,smul_smul,mul_comm]
  · rw [map_add,map_smul,map_smul,ku,kv,smul_zero,zero_add,smul_smul]

end
#print axioms duo_miss
#print axioms Stable.both
end E68.Prism
