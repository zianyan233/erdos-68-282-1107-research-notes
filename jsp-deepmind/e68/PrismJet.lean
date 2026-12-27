import PrismBW
namespace E68.Prism
open E68.Coupled Polynomial Finset
noncomputable section
set_option maxHeartbeats 2800000

def cv (x : V) (f : Series) := (x.1:Series)*f + (x.2:Series)*δ f
theorem cv_step {l t : Poly} {f : Series}
    (hf : δ (δ f) = (l:Series)*f + (t:Series)*δ f) (x : V) :
    cv (rise l t x) f = δ (cv x f) := by
  simp only [cv,rise,Polynomial.coe_add,Polynomial.coe_mul,δ_add,δ_mul,δ_poly,hf]
  ring
theorem cv_add (x y : V) (f : Series) : cv (x+y) f = cv x f+cv y f := by
  simp only [cv,Prod.fst_add,Prod.snd_add,Polynomial.coe_add];ring
theorem cv_sub (x y : V) (f : Series) : cv (x-y) f = cv x f-cv y f := by
  simp only [cv,Prod.fst_sub,Prod.snd_sub,Polynomial.coe_sub];ring
theorem cv_smul (d : Poly) (x : V) (f : Series) : cv (d • x) f = (d:Series)*cv x f := by
  simp only [cv,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Polynomial.coe_mul];ring
theorem cv_const (x : V) {f : Series} (hf : PowerSeries.coeff 0 f=1) :
    PowerSeries.coeff 0 (cv x f) = eval 0 x.1 := by
  have hδ := at_δ 0 f
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,Nat.cast_zero,zero_mul] at hf hδ ⊢
  rw [cv,map_add,map_mul,map_mul,hf,hδ,mul_one,mul_zero,add_zero]
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,coeff_zero_eq_eval_zero]

def star (n h : ℕ) : Fin 10 → Series :=
  let P := spr (n+h) h
  let H := sphi n h
  ![P,δ P,H,δ H,se n*P,se n*δ P,sb n*P,sb n*δ P,sw n*P,sw n*δ P]

theorem jet_pack (n h : ℕ) (x : R) :
    jet (star n h) (pack x) =
      cv (a x) (spr (n+h) h)+cv (j x) (sphi n h)+
      se n*cv (e x) (spr (n+h) h)+sb n*cv (u x) (spr (n+h) h)+sw n*cv (v x) (spr (n+h) h) := by
  rw [jet]
  simp only [Fin.sum_univ_succ]
  change ((a x).1:Series)*spr (n+h) h + (((a x).2:Series)*δ (spr (n+h) h)+
    (((j x).1:Series)*sphi n h+(((j x).2:Series)*δ (sphi n h)+
    (((e x).1:Series)*(se n*spr (n+h) h)+(((e x).2:Series)*(se n*δ (spr (n+h) h))+
    (((u x).1:Series)*(sb n*spr (n+h) h)+(((u x).2:Series)*(sb n*δ (spr (n+h) h))+
    (((v x).1:Series)*(sw n*spr (n+h) h)+(((v x).2:Series)*(sw n*δ (spr (n+h) h))+0))))))))) = _
  unfold cv
  ring

theorem star_init (n h : ℕ) : init (star n h) := by
  intro x
  have he : PowerSeries.coeff 0 (se n)=1 := by rw [se_at,ec_zero]
  have hb := sb_zero n
  have hw := sw_zero n
  have ca := cv_const (a x) (sp_zero (n+h) h)
  have cj := cv_const (j x) (sphi_zero n h)
  have ce' := cv_const (e x) (sp_zero (n+h) h)
  have cu := cv_const (u x) (sp_zero (n+h) h)
  rw [jet_pack]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at he hb hw ca cj ce' cu ⊢
  simp only [map_add,map_mul,he,hb,hw,ca,cj,ce',cu,one_mul,zero_mul,add_zero,light,eval_add]

theorem star_solves (n h : ℕ) : Conn.solves (system n (n+h) h) (star n h) := by
  intro Q
  obtain ⟨x,hx⟩ : ∃ x, pack x=Q := ⟨back Q,pack_back Q⟩
  rw [←hx,system_pack,jet_pack,jet_pack]
  have ha : a (F n (n+h) h x) =
      rise (L h) (T (n+h) h-X) (a x)+c n • e x+(2*c n) • u x := rfl
  have hj : j (F n (n+h) h x) = rise (L (h+1)) (X-T (n+h) h) (j x) := rfl
  have hu : u (F n (n+h) h x) =
      rise (L h) (T (n+h) h-X) (u x)-(2*c n) • u x+(2*(X:Poly)) • v x := rfl
  have hv : v (F n (n+h) h x) =
      rise (L h) (T (n+h) h-X) (v x)-(2*c n+1) • v x+(2*(X:Poly)) • u x := rfl
  rw [←show ∀ f : Series, δ f = PowerSeries.X*PowerSeries.derivative f from fun _ => rfl]
  simp only [ha,hj,e_F,hu,hv,cv_add,cv_sub,cv_smul,cv_step (sp_step (n+h) h),
    cv_step (sphi_step n h),δ_add,δ_mul,se_step,sb_step,sw_step,Polynomial.coe_add,
    Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_one,z]
  have h₂ : ((2:Poly):Series)=2 := by
    rw [show (2:Poly)=1+1 by ring,Polynomial.coe_add,Polynomial.coe_one];ring
  rw [h₂]
  ring

theorem ten_values {n h r l : ℕ} (hr : 3*r+3<h) (hn : 2*r+1<n)
    {P : Ten} (hp : ∀ i, (P i).natDegree ≤ r) (hne : P≠0)
    (hq : quiet (jet (star n h) P) l) (hv : 9*r+36<l)
    {w : Fin 10 → ℚ} (hw : ∀ i < 10+(10*r+45-l),
      test w (Conn.tower (system n (n+h) h) P i) = 0) : w=0 := by
  have h₀ : PowerSeries.coeff 0 (star n h 0) ≠ 0 := by
    change PowerSeries.coeff 0 (spr (n+h) h) ≠ 0
    rw [sp_zero];exact one_ne_zero
  exact eval10 hr (by omega) hn (star_init n h) (star_solves n h) h₀ hp hne hq hv hw

end
#print axioms star_init
#print axioms star_solves
#print axioms ten_values
end E68.Prism
