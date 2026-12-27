import FlatBase
/-! 四个整二次根的立方：常和证书。 -/
namespace Erdos1107.Flex.Chart
open Nat

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  x : ℕ
  y : ℕ
  z : ℕ

def Row.w (r : Row) := r.x^3*r.y^4*r.z^5

def Row.ok (r : Row) (d l : ℤ) : Bool :=
  decide (0<r.w ∧
    0<r.a*d^2+r.b*d*l+r.c*l^2 ∧
    0<r.a*d^2+r.b*d*(l+1)+r.c*(l+1)^2 ∧
    0≤2*r.a*d^2+r.b*d*(2*l+1)+2*r.c*l*(l+1))

def Row.q (r : Row) (H t : ℤ) := r.a*H^2+r.b*H*t+r.c*t^2

def Row.term (r : Row) (H t : ℕ) := r.w*(r.q H t).toNat^3

lemma Row.pos (r : Row) {d l H t : ℤ} (he : r.ok d l)
    (hd : 0<d) (hH : 0<H) (hl : l*H≤d*t) (hu : d*t≤(l+1)*H) :
    0<r.q H t := by
  unfold ok at he
  obtain ⟨_,ha,hb,hc⟩ := of_decide_eq_true he
  apply Flat.posQuad (sub_nonneg.mpr hu) (sub_nonneg.mpr hl) _ ha hc hb (pow_pos hd 2)
  · unfold q
    ring
  · simpa only [show ((l+1)*H-d*t+(d*t-l*H))=H by ring] using hH

lemma Row.checked (r : Row) {d l H t : ℕ} (he : r.ok d l)
    (hd : 0<d) (hH : 0<H) (hl : l*H≤d*t) (hu : d*t≤(l+1)*H) :
    0<r.term H t ∧ Full 3 (r.term H t) ∧
    (r.term H t:ℤ)=(r.w:ℤ)*(r.q H t)^3 := by
  have hq : 0<r.q H t := r.pos he (by exact_mod_cast hd)
    (by exact_mod_cast hH) (by exact_mod_cast hl) (by exact_mod_cast hu)
  unfold ok at he
  have hw := (of_decide_eq_true he).1
  unfold term
  refine ⟨?_,?_,?_⟩
  · exact Nat.mul_pos hw (Nat.pow_pos (by omega))
  · exact full_mul (full_mul (full_mul (full_pow _ _)
      (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _)))
      (full_of_le_full _ _ (by decide : 3≤5) (full_pow _ _))) (full_pow _ _)
  push_cast
  rw [Int.toNat_of_nonneg hq.le]

def Row.coeff (r : Row) (i : ℕ) : ℤ :=
  (r.w:ℤ) * match i with
  | 0 => r.a^3
  | 1 => 3*r.a^2*r.b
  | 2 => 3*r.a^2*r.c+3*r.a*r.b^2
  | 3 => r.b^3+6*r.a*r.b*r.c
  | 4 => 3*r.a*r.c^2+3*r.b^2*r.c
  | 5 => 3*r.b*r.c^2
  | _ => r.c^3

def eval6 (f : ℕ → ℤ) (H t : ℤ) : ℤ :=
  f 0*H^6+f 1*H^5*t+f 2*H^4*t^2+f 3*H^3*t^3+f 4*H^2*t^4+f 5*H*t^5+f 6*t^6

lemma Row.expand (r : Row) (H t : ℤ) : (r.w:ℤ)*(r.q H t)^3=eval6 r.coeff H t := by
  simp only [q,eval6,coeff]
  ring

lemma eval_add (f g : ℕ → ℤ) (H t : ℤ) :
    eval6 f H t+eval6 g H t=eval6 (fun i => f i+g i) H t := by
  unfold eval6
  ring

#print axioms Row.pos
#print axioms Row.checked
#print axioms Row.expand
#print axioms eval_add
end Erdos1107.Flex.Chart
