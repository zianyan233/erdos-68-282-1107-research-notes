import PrismMode
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1500000

theorem Dcoeff (x : Poly) (j : ℕ) : (D x).coeff j = x.coeff j * j := by
  cases j with
  | zero => simp [D]
  | succ j => rw [D,coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem half_step {u v f : Poly} (hu : u ≠ 0) (hf : eval 0 f ≤ 0)
    (he : 2*D u - u + v = f*u) : u.natDegree ≤ v.natDegree ∧
      (v.natDegree ≤ u.natDegree → f.natDegree = 0) := by
  by_cases hm : v.natDegree ≤ u.natDegree
  · have hg : f.natDegree = 0 := by
      by_cases hz : f=0
      · rw [hz,natDegree_zero]
      have hx : (f*u).natDegree ≤ u.natDegree := by
        rw [←he]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
          (max_le ?_ le_rfl)) hm)
        rw [two_mul];exact (natDegree_add_le _ _).trans (max_le (Ddeg u) (Ddeg u))
      rw [natDegree_mul hz hu] at hx;omega
    refine ⟨?_,fun _ => hg⟩
    by_contra! h
    rw [two_mul,eq_C_of_natDegree_eq_zero hg] at he
    have hc := congrArg (fun x : Poly => x.coeff u.natDegree) he
    simp only [coeff_add,coeff_sub,Dcoeff,coeff_eq_zero_of_natDegree_lt h,
      coeff_C_mul,coeff_zero_eq_eval_zero] at hc
    have hq : (u.natDegree:ℚ) ≥ 1 := by
      exact_mod_cast (show 1 ≤ u.natDegree by omega)
    have ht : eval 0 f = 2*(u.natDegree:ℚ)-1 := by
      apply mul_right_cancel₀ (show u.coeff u.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hu)
      linear_combination -hc
    linarith
  · exact ⟨by omega,fun h => (hm h).elim⟩

def osc (s : Poly) (x : V) : V :=
  (D x.1+2*X*x.2+s*x.1, D x.2+2*X*x.1+(s-1)*x.2)

theorem no_eigen {a b f : Poly} (hc : IsCoprime a b)
    (h1 : D a+2*X*b=f*a) (h2 : D b+2*X*a-b=f*b) : False := by
  have hf : eval 0 f ≤ 0 := by
    have hu := congrArg (eval (0:ℚ)) h1
    have hv := congrArg (eval (0:ℚ)) h2
    simp only [D,eval_add,eval_sub,eval_mul,eval_X,zero_mul,mul_zero,add_zero,
      zero_sub] at hu hv
    by_contra! hpos
    obtain ⟨x,y,hxy⟩ := hc
    have ha := (mul_eq_zero.mp hu.symm).resolve_left hpos.ne'
    have hb : eval 0 b = 0 := (mul_eq_zero.mp (show (eval 0 f+1)*eval 0 b=0 by
      linear_combination -hv)).resolve_left (by positivity)
    have hh := congrArg (eval (0:ℚ)) hxy
    simp [ha,hb] at hh
  have hu : 2*D (a+b)-(a+b)+(a-b)=(2*f-4*X)*(a+b) := by
    rw [Dadd];linear_combination 2*h1+2*h2
  have hv : 2*D (a-b)-(a-b)+(a+b)=(2*f+4*X)*(a-b) := by
    rw [Dsub];linear_combination 2*h1-2*h2
  have hz : ¬(a+b=0 ∧ a-b=0) := by
    rintro ⟨hx,hy⟩
    obtain ⟨x,y,hxy⟩ := hc
    have ha : a=0 := by
      apply mul_left_cancel₀ (show (2:Poly)≠0 by norm_num)
      linear_combination hx+hy
    have hb : b=0 := by
      apply mul_left_cancel₀ (show (2:Poly)≠0 by norm_num)
      linear_combination hx-hy
    simp [ha,hb] at hxy
  have hn : a+b ≠ 0 := by
    intro h
    rw [h] at hu;simp [D] at hu
    exact hz ⟨h,hu⟩
  have hm : a-b ≠ 0 := by
    intro h
    rw [h] at hv;simp [D] at hv
    exact hz ⟨hv,h⟩
  have hl := half_step hn (by simpa using (mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ 2 by norm_num) hf)) hu
  have hr := half_step hm (by simpa using (mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ 2 by norm_num) hf)) hv
  have hd := derivative_eq_zero.mpr (hl.2 hr.1)
  have he := derivative_eq_zero.mpr (hr.2 hl.1)
  have hw : derivative (8*X:Poly) = 0 := by
    rw [show (8*X:Poly)=2*f+4*X-(2*f-4*X) by ring,derivative_sub,he,hd,sub_zero]
  have h8 : (8:Poly)=C (8:ℚ) := by rw [map_ofNat]
  rw [h8,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,mul_one] at hw
  exact (C_ne_zero.mpr (by norm_num : (8:ℚ) ≠ 0)) hw

theorem pulse {x : V} (hx : x ≠ 0) (s : Poly) : det x (osc s x) ≠ 0 := by
  intro he
  rcases x with ⟨a,b⟩
  obtain ⟨u,v,hu,hv,hc⟩ := extract_gcd a b
  have hg : gcd a b ≠ 0 := by
    intro h
    rw [h,zero_mul] at hu hv
    exact hx (Prod.ext hu hv)
  generalize gcd a b = g at hu hv hg
  have hw : u*(D v+2*X*u-v)=v*(D u+2*X*v) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    simp only [det,osc] at he
    conv at he => rw [hu,hv]
    simp only [Dmul] at he
    linear_combination he
  have cp : IsCoprime u v := (gcd_isUnit_iff _ _).mp hc
  obtain ⟨f,hf⟩ := cp.dvd_of_dvd_mul_left (dvd_mul_right u (D v+2*X*u-v) |>.trans
    (dvd_of_eq hw))
  rw [hf] at hw
  by_cases h : u=0
  · rw [h] at hw hf;simp [D] at hf
    have hn : v≠0 := fun hz => hx (Prod.ext (by simpa [h] using hu) (by simpa [hz] using hv))
    simp [hn] at hf
  · exact no_eigen cp (f:=f) (by rw [mul_comm f];exact hf)
      (mul_left_cancel₀ h (by linear_combination hw))

end
#print axioms no_eigen
#print axioms pulse
end E68.Prism
