import SpineFull
import Mathlib.Algebra.CharP.Lemmas
namespace E68.Spine
open Function
noncomputable section
set_option maxHeartbeats 1800000
variable {A B C : Type} [AddCommGroup C]

def pre (u : A → A) : Module.End ℤ (A → C) where
  toFun g x := g (u x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def post (D : C →+ C) : Module.End ℤ (A → C) where
  toFun g x := D (g x)
  map_add' := by intro f g;funext x;exact map_add D _ _
  map_smul' := by intro n f;funext x;exact map_zsmul D n _

theorem power_pre (u : A → A) (f : A → C) (n : ℕ) (x : A) :
    ((pre (C:=C) u)^n) f x = f (u^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ih _

theorem power_post (D : C →+ C) (f : A → C) (n : ℕ) (x : A) :
    ((post D)^n) f x = D^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply']
    exact congrArg D ih

theorem power_sum (u v : A → A) (D : C →+ C)
    (f : A → C) (h : ∀ x, D (f x)=f (u x)+f (v x)) (n : ℕ) :
    ((post D)^n) f = ((pre (C:=C) u + pre (C:=C) v : Module.End ℤ (A → C))^n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : Commute (post D) (pre (C:=C) u + pre (C:=C) v : Module.End ℤ (A → C)) := by
      change post D * _ = _ * post D
      ext g a
      exact map_add D _ _
    have he : post D f=(pre (C:=C) u + pre (C:=C) v : Module.End ℤ (A → C)) f := funext h
    rw [pow_succ',mul_apply_eq_comp,ih,←mul_apply_eq_comp,
      (hc.pow_right n).eq,mul_apply_eq_comp,he,←mul_apply_eq_comp,pow_succ]

theorem power_split {p : ℕ} (hp : p.Prime) (hC : ∀ c : C, p • c=0)
    (u v : A → A) (huv : Function.Commute u v) (D : C →+ C)
    (f : A → C) (h : ∀ x, D (f x)=f (u x)+f (v x)) (x : A) :
    D^[p] (f x)=f (u^[p] x)+f (v^[p] x) := by
  have hc : Commute (pre (C:=C) u) (pre v) := by
    change pre u * _ = _ * pre u
    ext g a
    exact congrArg g (huv a).symm
  obtain ⟨r,hr⟩ := hc.exists_add_pow_prime_eq hp
  have hz : (p:Module.End ℤ (A → C))=0 := by
    ext g a
    exact hC (g a)
  rw [hz,zero_mul,zero_mul,zero_mul,add_zero] at hr
  rw [←power_post D f,power_sum u v D f h,hr,LinearMap.add_apply,Pi.add_apply,
    power_pre,power_pre]

variable [AddCommGroup A] [AddCommGroup B]
def curv (p : ℕ) (D : A → A) (x : A) := D^[p] x - D x

theorem tensor_curv {p : ℕ} (hp : p.Prime) (hC : ∀ c : C, p • c=0)
    (U : A → A) (V : B → B) (D : C →+ C) (f : A →+ B →+ C)
    (h : ∀ x y, D (f x y)=f (U x) y + f x (V y)) (x : A) (y : B) :
    curv p D (f x y) = f (curv p U x) y + f x (curv p V y) := by
  let u : A × B → A × B := fun a => (U a.1,a.2)
  let v : A × B → A × B := fun a => (a.1,V a.2)
  have hu : ∀ n, u^[n] (x,y)=(U^[n] x,y) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']
  have hv : ∀ n, v^[n] (x,y)=(x,V^[n] y) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']
  have he := power_split hp hC u v (fun _ => rfl) D
    (fun a => f a.1 a.2) (fun a => h a.1 a.2) (x,y)
  rw [hu,hv] at he
  simp only [curv,he,h,map_sub,AddMonoidHom.sub_apply]
  abel

end
#print axioms power_split
#print axioms tensor_curv
end E68.Spine
