import PrismEval
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1600000
abbrev z : Series := PowerSeries.X
abbrev kC := (PowerSeries.C : ℚ →+* Series)
def δ (f : Series) : Series := z * PowerSeries.derivative f
theorem at_δ (m : ℕ) (f : Series) :
    PowerSeries.coeff m (δ f) = m * PowerSeries.coeff m f := euler_coeff f m
theorem δ_add (f g : Series) : δ (f+g)=δ f+δ g := by simp [δ,mul_add]
theorem δ_mul (f g : Series) : δ (f*g)=δ f*g+f*δ g := by
  simp only [δ,Derivation.leibniz,smul_eq_mul];ring
theorem δ_poly (P : Poly) : δ (P:Series) = (D P:Series) := by
  simp [δ,D,z,PowerSeries.derivative_coe]

def spr (N h : ℕ) : Series := (E68.Bridge.scaleP N h:Series)
theorem sp_zero (N h : ℕ) : PowerSeries.coeff 0 (spr N h)=1 := by
  rw [spr,Polynomial.coeff_coe,coeff_zero_eq_eval_zero,E68.Bridge.scaleP_zero]
theorem sp_step (N h : ℕ) :
    δ (δ (spr N h)) = (L h:Series) * spr N h + ((T N h-X:Poly):Series) * δ (spr N h) := by
  have h₀ : D (D (E68.Bridge.scaleP N h)) = L h * E68.Bridge.scaleP N h +
      (T N h-X)*D (E68.Bridge.scaleP N h) := by
    have h₁ := (p_mode N h).2
    simp only [p,zero_mul,add_zero] at h₁
    have hx (q : ℚ) : D (C q)=0 := by simp [D]
    simp only [E68.Bridge.scaleP,Dmul,hx,zero_mul,zero_add,h₁]
    ring
  rw [spr,δ_poly,δ_poly,h₀,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul]

def hc (n h m : ℕ) : ℚ := ((h+m).factorial:ℚ)*(E68.Bridge.b n h+1).factorial /
    ((h.factorial:ℚ)*m.factorial*(E68.Bridge.b n h+1+m).factorial)
theorem hc_real (n h m : ℕ) : (hc n h m:ℝ) = E68.Bridge.hc n h m := by
  simp only [hc,E68.Bridge.hc];push_cast;rfl
theorem hc_next (n h m : ℕ) :
    ((m:ℚ)+1)*((n:ℚ)+h+h+2+m)*hc n h (m+1) = (h+m+1:ℚ)*hc n h m := by
  apply Rat.cast_injective (α:=ℝ)
  have he := E68.Bridge.hc_step n h m
  rw [E68.Bridge.b] at he
  push_cast at he ⊢
  rw [hc_real,hc_real]
  convert he using 1 <;> ring
def sphi (n h : ℕ) : Series := PowerSeries.mk (hc n h)
theorem sphi_at (n h m : ℕ) : PowerSeries.coeff m (sphi n h) = hc n h m :=
  PowerSeries.coeff_mk _ _
theorem sphi_zero (n h : ℕ) : PowerSeries.coeff 0 (sphi n h)=1 := by
  rw [sphi_at,hc];simp [Nat.factorial_ne_zero]
theorem sphi_step (n h : ℕ) :
    δ (δ (sphi n h)) = (L (h+1):Series)*sphi n h +
       ((X-T (n+h) h:Poly):Series)*δ (sphi n h) := by
  apply PowerSeries.ext
  intro m
  rw [L,T,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,
    Polynomial.coe_C,mul_assoc,sub_mul]
  rw [map_add,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
  simp only [at_δ]
  cases m with
  | zero => simp
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul,at_δ,sphi_at,Nat.cast_add,Nat.cast_succ]
    linear_combination hc_next n h m

def ec (n m : ℕ) : ℚ := (n.factorial:ℚ)/(n+m).factorial
theorem ec_zero (n : ℕ) : ec n 0=1 := by simp [ec,Nat.factorial_ne_zero]
theorem ec_next (n m : ℕ) : ((n:ℚ)+m+1)*ec n (m+1)=ec n m := by
  rw [ec,ec,←Nat.add_assoc,Nat.factorial_succ];push_cast;field_simp
def se (n : ℕ) : Series := PowerSeries.mk (ec n)
theorem se_at (n m : ℕ) : PowerSeries.coeff m (se n) = ec n m :=
  PowerSeries.coeff_mk _ _
theorem se_step (n : ℕ) : δ (se n) = ((X-c n:Poly):Series)*se n + (c n:Series) := by
  apply PowerSeries.ext
  intro m
  rw [c,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,sub_mul]
  simp only [map_add,map_sub,at_δ,PowerSeries.coeff_C_mul,se_at]
  cases m with
  | zero => simp [ec_zero]
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul,se_at,Nat.cast_succ,PowerSeries.coeff_C,
      Nat.succ_ne_zero,↓reduceIte]
    linear_combination ec_next n m

end
#print axioms sp_step
#print axioms sphi_step
#print axioms se_step
end E68.Prism
