import PrismBase
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1600000

theorem no_log {x y f : Poly} (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : f.natDegree ≠ 0) : D x*y-x*D y ≠ f*x*y := by
  intro he
  have hh : f ≠ 0 := fun h => hf (by rw [h,natDegree_zero])
  have h := natDegree_sub_le (D x*y) (x*D y)
  rw [he,natDegree_mul (mul_ne_zero hh hx) hy,natDegree_mul hh hx] at h
  have hl := (natDegree_mul_le (p := D x) (q := y)).trans (Nat.add_le_add_right (Ddeg x) _)
  have hr := (natDegree_mul_le (p := x) (q := D y)).trans (Nat.add_le_add_left (Ddeg y) _)
  omega

theorem lin_ne (s c : ℚ) (h : s ≠ 0) : (C s * X + C c).natDegree ≠ 0 := by
  intro he
  have hx := derivative_eq_zero.mpr he
  simp [derivative_mul,h] at hx

def rise (l t : Poly) (x : V) : V := (D x.1+l*x.2,D x.2+x.1+t*x.2)
def isMode (l t s : Poly) (y : V) : Prop :=
  D y.1+s*y.1=y.2 ∧ D y.2+s*y.2=l*y.1+t*y.2

theorem response {s l t : Poly} {y : V} (hs : isMode l t s y) (x : V) :
    dot (rise l t x) y = D (dot x y)+s*dot x y := by
  rcases hs with ⟨h₁,h₂⟩
  simp only [dot,rise,Dadd,Dmul]
  linear_combination -x.1*h₁-x.2*h₂

def p (N h : ℕ) : V := (raw N h,D (raw N h))
def q (N h : ℕ) : V := (flip (raw h N),D (flip (raw h N))-X*flip (raw h N))
def L (h : ℕ) : Poly := C (h:ℚ)*X
def T (N h : ℕ) : Poly := C ((N:ℚ)+h+1)
def jp (N h : ℕ) : V := ((p N h).1,(p N h).2+(X-T N h)*(p N h).1)
def jq (N h : ℕ) : V := ((q N h).1,(q N h).2+(X-T N h)*(q N h).1)

theorem p_mode (N h : ℕ) : isMode (L h) (T N h-X) 0 (p N h) := by
  simp only [isMode,p,zero_mul,add_zero,true_and,L,T,D,derivative_mul,derivative_X]
  have he := raw_equation N h
  simp only [map_add,map_one] at he ⊢
  linear_combination X*he

theorem q_mode (N h : ℕ) : isMode (L h) (T N h-X) (-X) (q N h) := by
  have hp := (p_mode h N).2
  simp only [p,zero_mul,add_zero,L,T] at hp
  have ht := congrArg (fun x => flip x) hp
  have he : D (D (flip (raw h N))) =
     C (N:ℚ)*(-X)*flip (raw h N)+(C ((h:ℚ)+N+1)-(-X))*D (flip (raw h N)) := by
    rw [flip_D,flip_D];simp only [flip,add_comp,mul_comp,sub_comp,C_comp,X_comp] at ht ⊢
    exact ht
  have hx : D X=X := by simp [D]
  simp only [q,isMode,L,T,Dsub,Dmul,he,hx,map_add,map_one]
  constructor <;> ring

theorem j_mode {N h : ℕ} {s : Poly} {y : V}
    (hy : isMode (L h) (T N h-X) s y) :
    isMode (L (h+1)) (X-T N h) (s+(X-T N h)) (y.1,y.2+(X-T N h)*y.1) := by
  rcases hy with ⟨h1,h2⟩
  have hx : D (X-T N h)=X := by simp [D,T]
  have he : L (h+1) = L h + X := by simp [L,add_mul]
  simp only [isMode,Dadd,Dmul,hx,he]
  constructor
  · linear_combination h1
  · linear_combination h2+(X-T N h)*h1

theorem jp_mode (N h : ℕ) : isMode (L (h+1)) (X-T N h) (X-T N h) (jp N h) := by
  simpa only [zero_add,jp] using j_mode (p_mode N h)

theorem jq_mode (N h : ℕ) : isMode (L (h+1)) (X-T N h) (-T N h) (jq N h) := by
  simpa only [show (-X)+(X-T N h) = -T N h by ring,jq] using j_mode (q_mode N h)

theorem independent (N h : ℕ) : det (p N h) (q N h) ≠ 0 := by
  have hx := raw_ne N h
  have hy : flip (raw h N) ≠ 0 := by
    intro he;apply rawNZ h N;rw [←flip_zero,he,eval_zero]
  intro he
  apply no_log hx hy (f:=-X) (by simp)
  simp only [p,q,det] at he
  linear_combination -he

theorem j_independent (N h : ℕ) : det (jp N h) (jq N h) ≠ 0 := by
  have he : det (jp N h) (jq N h) = det (p N h) (q N h) := by
    simp only [jp,jq,det];ring
  rw [he];exact independent N h

theorem split {x u v : V} (h : det u v ≠ 0) (h1 : dot x u = 0)
    (h2 : dot x v = 0) : x = 0 := by
  unfold dot at h1 h2
  apply Prod.ext
  · change x.1 = 0
    apply (mul_eq_zero.mp (show det u v * x.1 = 0 by
      unfold det;linear_combination v.2*h1-u.2*h2)).resolve_left h
  · change x.2 = 0
    apply (mul_eq_zero.mp (show det u v * x.2 = 0 by
      unfold det;linear_combination u.1*h2-v.1*h1)).resolve_left h

end
#print axioms p_mode
#print axioms q_mode
#print axioms jp_mode
#print axioms jq_mode
#print axioms independent
end E68.Prism
