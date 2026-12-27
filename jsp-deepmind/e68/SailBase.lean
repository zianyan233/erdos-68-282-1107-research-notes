import PrismOriginal
namespace E68.Sail
open E68.Coupled E68.Prism Polynomial
noncomputable section
set_option maxHeartbeats 1600000

def τ (n h : ℕ) : ℚ := (n:ℚ)+h+h+1
def hZ (n h : ℕ) : Series := kC (τ n h) - z
def f₂ (n h : ℕ) : Series := δ (sphi n h) + hZ n h * sphi n h
def ke (h : ℕ) : Series := kC h * z
theorem dC (x : ℚ) : δ (kC x)=0 := by
  apply PowerSeries.ext
  intro m
  rw [at_δ,map_zero]
  cases m <;> simp [kC,PowerSeries.coeff_C]
theorem dz : δ z=z := by simp [z,δ]
theorem dsub (x y : Series) : δ (x-y) = δ x-δ y := by simp [δ,mul_sub]
theorem dhZ (n h : ℕ) : δ (hZ n h) = -z := by rw [hZ,dsub,dC,dz,zero_sub]

theorem dp (n h : ℕ) : δ (δ (spr (n+h) h)) =
    ke h * spr (n+h) h + hZ n h * δ (spr (n+h) h) := by
  rw [sp_step,L,T,ke,hZ,τ,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_C,
    Polynomial.coe_C,Polynomial.coe_X,Nat.cast_add]

theorem df (n h : ℕ) : δ (f₂ n h)=ke h * sphi n h := by
  rw [f₂,δ_add,δ_mul,dhZ,sphi_step,L,T,ke,hZ,τ,Polynomial.coe_mul,
    Polynomial.coe_sub,Polynomial.coe_C,Polynomial.coe_C,Polynomial.coe_X,
    Nat.cast_add,Nat.cast_succ]
  push_cast
  simp only [kC,z,map_add,map_one,map_zero]
  ring

def wedge (n h : ℕ) : Series :=
  spr (n+h) h * f₂ n h - δ (spr (n+h) h) * sphi n h
theorem dwedge (n h : ℕ) : δ (wedge n h)=0 := by
  rw [wedge,dsub,δ_mul,δ_mul,df,dp,f₂];ring

theorem dconst {g : Series} (hg : δ g = 0) : g = kC (PowerSeries.coeff 0 g) := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [kC]
  | succ m =>
    rw [PowerSeries.coeff_C,ite_eq_right (Nat.succ_ne_zero _)]
    have he := at_δ (m+1) g
    rw [hg,map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

theorem wedge_const (n h : ℕ) : wedge n h=kC (τ n h) := by
  have hp := sp_zero (n+h) h
  have hf := sphi_zero n h
  have hd := at_δ 0 (spr (n+h) h)
  have hq := at_δ 0 (sphi n h)
  rw [dconst (dwedge n h)]
  congr 1
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,Nat.cast_zero,zero_mul] at hp hf hd hq ⊢
  simp [wedge,f₂,hZ,kC,z,hp,hf,hd,hq]

theorem bessel_reg : δ (sb 0) = 2*(z*sw 0) ∧ δ (z*sw 0) = 2*z^2*sb 0 := by
  rw [sb_step,δ_mul,dz,sw_step]
  simp only [c,Nat.cast_zero,map_zero,Polynomial.coe_zero]
  constructor <;> ring

end
#print axioms df
#print axioms wedge_const
#print axioms bessel_reg
end E68.Sail
