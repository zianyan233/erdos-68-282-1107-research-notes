import SailBase
namespace E68.Sail
open E68.Coupled E68.Prism E68.Slide E68.Differences E68.Bridge Polynomial
noncomputable section
set_option maxHeartbeats 1600000

theorem radd {g f : Series} {w u : ℝ} (hf : Reads f u) (hg : Reads g w) :
    Reads (f+g) (u+w) :=
  (HasSum.add hf hg).congr_fun (fun i => by rw [map_add,Rat.cast_add])

theorem rsub {g f : Series} {w u : ℝ} (hf : Reads f u) (hg : Reads g w) :
    Reads (f-g) (u-w) :=
  (HasSum.sub hf hg).congr_fun (fun i => by rw [map_sub,Rat.cast_sub])

def ff (n h : ℕ) : ℝ := phi n h (h+1)+(b n h:ℝ)*phi n h h

theorem read_f₂ (n h : ℕ) : Reads (f₂ n h) (ff n h) := by
  apply radd (read_Dphi n h)
  have hx := (read_phi n h).scale (C (τ n h)-X)
  rw [Polynomial.coe_sub,Polynomial.coe_C,Polynomial.coe_X,eval_sub,eval_C,eval_X] at hx
  have ht : (↑(τ n h - 1):ℝ) = b n h := by unfold τ Bridge.b;push_cast;ring
  rw [ht] at hx
  exact hx

theorem read_wedge (n h : ℕ) :
    pval n h * ff n h - dval n h * phi n h h = (↑(τ n h):ℝ) := by
  have hl := (read_f₂ n h).scale (scaleP (n+h) h)
  have hr := (read_phi n h).scale (D (scaleP (n+h) h))
  rw [←K0] at hl
  rw [←dval_eq] at hr
  have he := rsub hl hr
  have ht : Reads (wedge n h) (pval n h * ff n h - dval n h * phi n h h) := by
    rw [wedge,spr,δ_poly]
    exact he
  rw [wedge_const] at ht
  have hc := reads_one.scale (C (τ n h))
  rw [Polynomial.coe_C,mul_one,eval_C,mul_one] at hc
  exact HasSum.unique ht hc

def w₁ (n h : ℕ) (a : ℤ) (m : ℕ) : ℤ :=
  I n h (h+1) a m - b n h * I n h h a m
def w₂ (n h : ℕ) (a : ℤ) (m : ℕ) : ℤ := I n h h a m
def G₁ (n h : ℕ) : ℝ :=
  den n h * (-1:ℝ)^h * phi n h h - num n h * (r 1 n-r 2 n) * pval n h
def G₂ (n h : ℕ) : ℝ :=
  den n h * (-1:ℝ)^h * ff n h - num n h * (r 1 n-r 2 n) * dval n h

theorem G_det (n h : ℕ) :
    pval n h * G₂ n h - dval n h * G₁ n h = den n h * (-1:ℝ)^h * (↑(τ n h):ℝ) := by
  unfold G₁ G₂
  linear_combination (den n h:ℝ) * (-1:ℝ)^h * read_wedge n h

theorem G_ne {n h : ℕ} (hh : h+h≤n) :
    G₁ n h ≠ 0 ∨ G₂ n h ≠ 0 := by
  have he := den_eq hh
  have hd : den n h ≠ 0 := by
    intro hz; rw [hz,mul_zero] at he;exact (Nat.factorial_ne_zero n) he.symm
  have ht : (↑(τ n h):ℝ) ≠ 0 := by unfold τ;push_cast;positivity
  have hx := G_det n h
  by_contra! hc
  rw [hc.1,hc.2,mul_zero,mul_zero,sub_zero] at hx
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero _ (by norm_num))) ht hx.symm

theorem GW (n h : ℕ) (a : ℤ) (m : ℕ) :
    (w₁ n h a m:ℝ)*G₁ n h+(w₂ n h a m:ℝ)*G₂ n h = row n h a m (r 1 n-r 2 n) := by
  simp only [w₁,w₂,G₁,G₂,dval,pval,ff,row,Bridge.F,pow_succ]
  push_cast;ring
theorem w_ne {n h : ℕ} {a : ℤ} {m : ℕ}
    (ht : I n h h a m ≠ 0 ∨ I n h (h+1) a m ≠ 0) :
    w₁ n h a m ≠ 0 ∨ w₂ n h a m ≠ 0 := by
  by_contra! hx
  simp only [w₁,w₂] at hx
  obtain ⟨ha,hb⟩ := hx
  rw [hb,mul_zero,sub_zero] at ha
  exact ht.elim (· hb) (· ha)

theorem actual {n h : ℕ} (hn : 1 ≤ n) (hh : h+h≤n) (a : ℤ) {m : ℕ} (hm : 0<m) :
    (w₁ n h a m ≠ 0 ∨ w₂ n h a m ≠ 0) ∧
    (w₁ n h a m:ℝ)*G₁ n h+(w₂ n h a m:ℝ)*G₂ n h =
      den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
        (a - (m:ℝ)*E68.Quad.c n - m * gap n 1/(n.factorial:ℝ)^2) :=
  ⟨w_ne (nontrivial n h a hm),(GW n h a m).trans (real_row hn hh a m)⟩

theorem actual_of_rat {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n h : ℕ} (hn : 2 ≤ n) (hh : h+h ≤ n) :
    ∃ a : ℤ, let m := q.den * E68.Transfer.stripped n
             (w₁ n h a m ≠ 0 ∨ w₂ n h a m ≠ 0) ∧
             (w₁ n h a m:ℝ)*G₁ n h+(w₂ n h a m:ℝ)*G₂ n h =
               den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
                 (-(m:ℝ)*gap n 1/(n.factorial:ℝ)^2) := by
  obtain ⟨a,ht,he⟩ := Bridge.original hq hn hh
  exact ⟨a,w_ne ht,(GW n h a _).trans he⟩

end
#print axioms read_wedge
#print axioms G_det
#print axioms actual
#print axioms actual_of_rat
end E68.Sail
