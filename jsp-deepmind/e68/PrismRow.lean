import PrismGauge
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 2000000

abbrev R := V × V × V × V × V
def a : R →ₗ[Poly] V := ⟨⟨fun x => x.1,by intros;rfl⟩,by intros;rfl⟩
def j : R →ₗ[Poly] V := ⟨⟨fun x => x.2.1,by intros;rfl⟩,by intros;rfl⟩
def e : R →ₗ[Poly] V := ⟨⟨fun x => x.2.2.1,by intros;rfl⟩,by intros;rfl⟩
def u : R →ₗ[Poly] V := ⟨⟨fun x => x.2.2.2.1,by intros;rfl⟩,by intros;rfl⟩
def v : R →ₗ[Poly] V := ⟨⟨fun x => x.2.2.2.2,by intros;rfl⟩,by intros;rfl⟩
theorem row_ext {x y : R} (ha : a x=a y) (hj : j x=j y) (he : e x=e y)
    (hu : u x=u y) (hv : v x=v y) : x=y :=
  Prod.ext ha (Prod.ext hj (Prod.ext he (Prod.ext hu hv)))

def low (r : ℕ) (x : R) := cap r (a x) ∧ cap r (j x) ∧ cap r (e x) ∧ cap r (u x) ∧ cap r (v x)
def light (x : R) := eval 0 ((a x).1+(j x).1+(e x).1+(u x).1)
def F (n N h : ℕ) (x : R) : R :=
  let k := rise (L h) (T N h-X)
  (k (a x)+c n • e x+(2*c n) • u x,
   rise (L (h+1)) (X-T N h) (j x),
   k (e x)+(X-c n) • e x,
   k (u x)-(2*c n) • u x+(2*(X:Poly)) • v x,
   k (v x)-(2*c n+1) • v x+(2*(X:Poly)) • u x)

def hue (n : ℕ) : R →ₗ[Poly] V :=
  (X:Poly)^(2*n) • a + (X^n*ce n) • e + cb n • u + cw n • v

def atV (y : V) : V →ₗ[Poly] Poly where
  toFun x := dot x y
  map_add' := by intros;simp only [dot,Prod.fst_add,Prod.snd_add];ring
  map_smul' := by intros;simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    RingHom.id_apply];ring
def look (f : R →ₗ[Poly] V) (y : V) : R →ₗ[Poly] Poly := (atV y).comp f
def twin (y : V) : R →ₗ[Poly] V := (look u y).prod (look v y)

theorem look_eq (f : R →ₗ[Poly] V) (y : V) (x : R) : look f y x = dot (f x) y := rfl
theorem twin_eq (y : V) (x : R) : twin y x = (dot (u x) y,dot (v x) y) := rfl
theorem dot_add (x y z : V) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot,Prod.fst_add,Prod.snd_add];ring
theorem dot_sub (x y z : V) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub];ring
theorem dot_smul (s : Poly) (x y : V) : dot (s • x) y = s * dot x y := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring

variable {n N h r : ℕ} {s : Poly} {y : V}
theorem j_cut (hy : isMode (L (h+1)) (X-T N h) s y) : Cut (F n N h) s (look j y) :=
  fun x => response hy (j x)

theorem e_cut (hy : isMode (L h) (T N h-X) s y) :
    Cut (F n N h) (s+(X-c n)) (look e y) := by
  intro x
  have he : e (F n N h x) = rise (L h) (T N h-X) (e x)+(X-c n) • e x := rfl
  rw [look_eq,look_eq,he,dot_add,dot_smul,response hy];ring

theorem hue_eq (n : ℕ) (x : R) :
    hue n x = (X:Poly)^(2*n) • a x + (X^n*ce n) • e x + cb n • u x + cw n • v x := rfl

theorem hue_cut (hy : isMode (L h) (T N h-X) s y) :
    Cut (F n N h) (s-2*c n) (look (hue n) y) := by
  intro x
  have hh : hue n (F n N h x) = rise (L h) (T N h-X) (hue n x) - (2*c n) • hue n x :=
    rise_cb n _ _ (a x) (e x) (u x) (v x)
  rw [look_eq,look_eq,hh,dot_sub,dot_smul,response hy];ring

theorem twin_duo (hy : isMode (L h) (T N h-X) s y) :
    Duo (F n N h) (s-2*c n) (twin y) := by
  intro x
  have hu : u (F n N h x) =
      rise (L h) (T N h-X) (u x)-(2*c n) • u x+(2*(X:Poly)) • v x := rfl
  have hv : v (F n N h x) =
      rise (L h) (T N h-X) (v x)-(2*c n+1) • v x+(2*(X:Poly)) • u x := rfl
  rw [twin_eq,twin_eq,hu,hv]
  apply Prod.ext <;> simp only [osc,dot_add,dot_sub,dot_smul,response hy] <;> ring

theorem p_hit (hr : r < h) {z : V} (hz : cap r z) (hne : z ≠ 0) :
    dot z (p N h) ≠ 0 := by
  simpa only [p,zero_mul,add_zero] using
    apart (clean N h) 0 (by rw [raw_degree];exact hr) hz hne
theorem q_hit (hr : r < N) {z : V} (hz : cap r z) (hne : z ≠ 0) :
    dot z (q N h) ≠ 0 := by
  simpa only [q,neg_mul,←sub_eq_add_neg] using
    apart (flip_clean h N) (-X) (by rw [flip_deg,raw_degree];exact hr) hz hne
theorem jp_hit (hr : r < h) {z : V} (hz : cap r z) (hne : z ≠ 0) :
    dot z (jp N h) ≠ 0 :=
  apart (clean N h) (X-T N h) (by rw [raw_degree];exact hr) hz hne

end
#print axioms hue_cut
#print axioms twin_duo
end E68.Prism
