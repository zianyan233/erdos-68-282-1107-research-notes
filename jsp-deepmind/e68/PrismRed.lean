import PrismFlat
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1800000

def red (n : ℕ) : R →ₗ[Poly] V := (X:Poly)^n • a + ce n • e
def wave (n : ℕ) (x y : R) := det (red n x) (e y)+det (e x) (red n y)
theorem wave_self (n : ℕ) (x : R) : wave n x x = 0 := by simp only [wave,det];ring

variable {n N h r : ℕ} {x y : R}
theorem red_F (hu : u x=0) : red n (F n N h x) =
    rise (L h) (T N h-X) (red n x)-c n • red n x := by
  have h₀ : a (F n N h x) =
      rise (L h) (T N h-X) (a x)+c n • e x+(2*c n) • u x := rfl
  have h₁ : e (F n N h x) =
      rise (L h) (T N h-X) (e x)+(X-c n) • e x := rfl
  change (X:Poly)^n • a (F n N h x) + ce n • e (F n N h x) = _
  rw [h₀,h₁,hu,smul_zero,add_zero]
  exact rise_ce _ _ _ (a x) (e x)

theorem e_F (n N h : ℕ) (x : R) : e (F n N h x) =
    rise (L h) (T N h-X) (e x)+(X-c n) • e x := rfl

theorem u_F (n N h : ℕ) (hu : u x=0) (hv : v x=0) :
    u (F n N h x) = 0 ∧ v (F n N h x) = 0 := by
  have hu' : u (F n N h x) =
      rise (L h) (T N h-X) (u x)-(2*c n) • u x+(2*(X:Poly)) • v x := rfl
  have hv' : v (F n N h x) =
      rise (L h) (T N h-X) (v x)-(2*c n+1) • v x+(2*(X:Poly)) • u x := rfl
  simp [hu',hv',hu,hv,rise_zero]

theorem wr_pair (l t b d : Poly) (x y : V) :
    det (rise l t x+b • x) y + det x (rise l t y+d • y) = D (det x y)+(t+b+d)*det x y := by
  have he := rise_det l t x y
  simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
  linear_combination he

theorem wave_F (hu : u x=0) (hv : v x=0) : wave n x (F n N h (F n N h x)) =
    D (wave n x (F n N h x))+(T N h-2*c n)*wave n x (F n N h x) := by
  suffices hh : ∀ y, u y=0 → wave n (F n N h x) y + wave n x (F n N h y) =
      D (wave n x y)+(T N h-2*c n)*wave n x y by
    simpa only [wave_self,zero_add] using hh (F n N h x) (u_F _ _ _ hu hv).1
  intro y hy
  simp only [wave,red_F hu,red_F hy,e_F,Dadd,sub_eq_add_neg,←neg_smul]
  have h₁ := wr_pair (L h) (T N h-X) (-(c n)) (X-c n) (red n x) (e y)
  have h₂ := wr_pair (L h) (T N h-X) (X-c n) (-(c n)) (e x) (red n y)
  simp only [sub_eq_add_neg] at h₁ h₂
  linear_combination h₁+h₂

theorem red_det (n N h : ℕ) (x : R) :
    det (e x) (e (F n N h (F n N h x))) =
    D (det (e x) (e (F n N h x))) + (T N h+X-2*c n)*det (e x) (e (F n N h x)) := by
  have he := wr_pair (L h) (T N h-X) (X-c n) (X-c n) (e x) (e (F n N h x))
  rw [←e_F,←e_F,show (T N h-X)+(X-c n)+(X-c n)=T N h+X-2*c n by ring] at he
  simpa only [det,mul_comm (e (F n N h x)).2 (e (F n N h x)).1,sub_self,zero_add] using he

theorem tri_wave (h₀ : tri (F n N h) e x=0) :
    det (e x) (e (F n N h x)) * wave n x (F n N h (F n N h x)) -
      det (e x) (e (F n N h (F n N h x))) * wave n x (F n N h x) = 0 := by
  have he := congrArg (wave n x) h₀
  simp only [wave,tri,map_add,map_sub,map_smul,map_zero,det,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,
    smul_eq_mul] at he
  unfold wave det
  linear_combination he

theorem red_order (hn : 0<n) (hu : u x=0) (hv : v x=0)
    (hd : det (e x) (e (F n N h x)) ≠ 0) (h₀ : tri (F n N h) e x=0) :
    n ≤ (det (e x) (e (F n N h x))).natDegree := by
  have hz : wave n x (F n N h x) = 0 := by
    by_contra hw
    have he := tri_wave h₀
    rw [wave_F hu hv,red_det] at he
    apply no_log hw hd (f:=X) (by simp)
    linear_combination he
  have hc : IsCoprime X (2*ce n) := by
    apply (irreducible_X.isCoprime_or_dvd _).resolve_right
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul]
    exact mul_ne_zero (by norm_num) (ceNZ hn)
  have he : X^n ∣ (2*ce n) * det (e x) (e (F n N h x)) := by
    let y := F n N h x
    refine ⟨-(det (a x) (e y) + det (e x) (a y)),?_⟩
    have hr : ∀ z, red n z = (X:Poly)^n • a z + ce n • e z := fun _ => rfl
    change wave n x y = 0 at hz
    simp only [wave,hr,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at hz
    change 2*ce n * det (e x) (e y) = _
    unfold det
    linear_combination hz
  have hh : X^n ∣ det (e x) (e (F n N h x)) := hc.pow_left.dvd_of_dvd_mul_left he
  simpa only [natDegree_X_pow] using natDegree_le_of_dvd hh hd

end
#print axioms red_order
end E68.Prism
