import PrismSplit
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1800000

def c (n : ℕ) : Poly := C (n:ℚ)
theorem Dc (n : ℕ) : D (c n) = 0 := by simp [D,c]
theorem cs (n : ℕ) : c (n+1) = c n + 1 := by simp [c]
theorem cn {n : ℕ} (hn : 0 < n) : eval 0 (c n) ≠ 0 := by simp [c,hn.ne']
def ce : ℕ → Poly
  | 0 => 0
  | n+1 => c (n+1)*(ce n - X^n)
def cb : ℕ → Poly
  | 0 => 0
  | n+1 => c (n+1)^2 * (cb n - X^(2*n))
def cw : ℕ → Poly
  | 0 => 0
  | n+1 => c (n+1)^2 * cw n - c (n+1) * X^(2*n+1)

theorem Dn (n : ℕ) : D (X^n) = c n * X^n := Dpow n
theorem Dnn (n : ℕ) : D (X^(2*n)) = 2*c n * X^(2*n) := by
  rw [Dn];simp [c,two_mul]
theorem Dnn1 (n : ℕ) : D (X^(2*n+1)) = (2*c n+1) * X^(2*n+1) := by
  rw [Dn];simp [c,two_mul]

theorem ce_step (n : ℕ) : D (ce n) = X * ce n + c n * X^n := by
  induction n with
  | zero => simp [c,ce,D]
  | succ n ih =>
    rw [ce,Dmul,Dc,Dsub,ih,Dn,cs,pow_succ];ring

theorem cb_step (n : ℕ) :
    D (cb n) = 2*X*cw n + 2*c n*X^(2*n) ∧ D (cw n) = -cw n+2*X*cb n := by
  induction n with
  | zero => simp [c,cb,cw,D]
  | succ n ih =>
    have ht : D (c (n+1)^2)=0 := by simp [D,c]
    simp only [cb,cw,Dmul,Dsub,ht,Dc,ih.1,ih.2,Dnn,Dnn1]
    rw [cs,show 2*(n+1)=2*n+1+1 by omega,pow_succ _ (2*n+1),pow_succ _ (2*n)]
    constructor <;> ring

theorem ceNZ {n : ℕ} (hn : 0 < n) : eval 0 (ce n) ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ce,eval_mul,eval_sub,eval_pow,eval_X]
    apply mul_ne_zero (cn hn)
    by_cases hz : n=0
    · simp [hz,ce]
    · rw [zero_pow hz,sub_zero];exact ih (Nat.pos_of_ne_zero hz)

theorem cbNZ {n : ℕ} (hn : 0 < n) : eval 0 (cb n) ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cb,eval_mul,eval_sub,eval_pow,eval_pow,eval_X]
    apply mul_ne_zero (pow_ne_zero _ (cn hn))
    by_cases hz : n=0
    · simp [hz,cb]
    · rw [zero_pow (by omega : 2*n≠0),sub_zero];exact ih (Nat.pos_of_ne_zero hz)

theorem rise_smul (l t s : Poly) (x : V) :
    rise l t (s • x) = D s • x + s • rise l t x := by
  apply Prod.ext <;> simp only [rise,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,
    Prod.snd_add,smul_eq_mul,Dmul] <;> ring

theorem rise_add (l t : Poly) (x y : V) :
    rise l t (x+y) = rise l t x + rise l t y := by
  apply Prod.ext <;> simp only [rise,Prod.fst_add,Prod.snd_add,Dadd] <;> ring

theorem rise_zero (l t : Poly) : rise l t 0 = 0 := by simp [rise,D]

theorem rise_det (l t : Poly) (u v : V) :
    det (rise l t u) v + det u (rise l t v) = D (det u v)+t*det u v := by
  simp only [rise,det,Dsub,Dmul];ring

theorem rise_ce (n : ℕ) (l t : Poly) (a e : V) :
    (X:Poly)^n • (rise l t a + c n • e) + ce n • (rise l t e + (X-c n) • e) =
    rise l t ((X:Poly)^n • a + ce n • e) - c n • ((X:Poly)^n • a + ce n • e) := by
  rw [rise_add,rise_smul,rise_smul,Dn,ce_step]
  module

theorem rise_cb (n : ℕ) (l t : Poly) (a e u v : V) :
    (X:Poly)^(2*n) • (rise l t a + c n • e + (2*c n) • u) +
    (X^n*ce n) • (rise l t e + (X-c n) • e) +
    cb n • (rise l t u - (2*c n) • u + (2*(X:Poly)) • v) +
    cw n • (rise l t v - (2*c n+1) • v + (2*(X:Poly)) • u) =
    rise l t ((X:Poly)^(2*n) • a + (X^n*ce n) • e + cb n • u + cw n • v) -
    (2*c n) • ((X:Poly)^(2*n) • a + (X^n*ce n) • e + cb n • u + cw n • v) := by
  simp only [rise_add,rise_smul,Dmul,Dn,ce_step,(cb_step n).1,(cb_step n).2,
    two_mul n,pow_add]
  module

end
#print axioms rise_cb
#print axioms rise_ce
end E68.Prism
