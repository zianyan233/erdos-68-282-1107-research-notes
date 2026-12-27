import LastLinear
import SixRow

namespace Erdos1107.Flex.Contact
open Nat Chart

def value (r : Row) (h t : ℤ) : ℕ := r.w*(r.q h t).toNat^3

lemma val_check (r : Row) {h t G l : ℤ} (he : r.ok G l)
    (hg : 0<G) (hh : 0<h) (hl : l*h≤G*t) (hr : G*t≤(l+1)*h) :
    0<value r h t ∧ Full 3 (value r h t) ∧
    (value r h t:ℤ)=(r.w:ℤ)*(r.q h t)^3 := by
  have hq := r.pos he hg hh hl hr
  unfold Row.ok at he
  have hw := (of_decide_eq_true he).1
  unfold value
  refine ⟨Nat.mul_pos hw (Nat.pow_pos (by omega)),?_,?_⟩
  · exact full_mul (full_mul (full_mul (full_pow _ _)
      (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _)))
      (full_of_le_full _ _ (by decide : 3≤5) (full_pow _ _))) (full_pow _ _)
  push_cast
  rw [Int.toNat_of_nonneg hq.le]

def last (u v f g : ℤ) (i : ℕ) : ℤ :=
  -match i with
  | 0 => u^5*f
  | 1 => 5*u^4*v*f+u^5*g
  | 2 => 10*u^3*v^2*f+5*u^4*v*g
  | 3 => 10*u^2*v^3*f+10*u^3*v^2*g
  | 4 => 5*u*v^4*f+10*u^2*v^3*g
  | 5 => v^5*f+5*u*v^4*g
  | _ => v^5*g

lemma last_eq (u v f g h t : ℤ) :
    (-(u*h+v*t))^5*(f*h+g*t) = eval6 (last u v f g) h t := by
  simp only [eval6,last]
  ring

structure Data where
  m : ℕ
  J : ℕ
  F : ℕ
  G : ℕ
  u : ℕ
  v : ℕ
  x : Row
  y : Row
  z : Row
  i : ℕ
  j : ℕ
  k : ℕ

def Data.coeff (d : Data) (i : ℕ) :=
  d.x.coeff i+d.y.coeff i+d.z.coeff i+last d.u d.v d.F d.G i

def Data.ok (d : Data) : Bool :=
  let l : ℤ := (d.J:ℤ)-d.F
  decide (0<d.G ∧ d.G ∣ d.v^2 ∧ d.G*d.u+d.v*(d.J+1)<d.v*d.F ∧
    Nat.gcd d.F d.G=d.i^3*d.j^4*d.k^5 ∧
    d.x.ok d.G l ∧ d.y.ok d.G l ∧ d.z.ok d.G l ∧
    d.coeff 0=d.m ∧ d.coeff 1=0 ∧ d.coeff 2=0 ∧ d.coeff 3=0 ∧
    d.coeff 4=0 ∧ d.coeff 5=0 ∧ d.coeff 6=0)

lemma positive_s {G F u v J W H : ℕ} {t : ℤ} (hH : 0<H)
    (hs : G*u+v*(J+1)<v*F) (hr : W≤(J+1)*H)
    (e : (W:ℤ)=(F:ℤ)*H+(G:ℤ)*t) : 0 < -((u:ℤ)*H+(v:ℤ)*t) := by
  have hb : ((G:ℤ)*u+(v:ℤ)*(J+1))*H < (v:ℤ)*F*H := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_right hs hH
  have hb' : (v:ℤ)*(W:ℤ) ≤ (v:ℤ)*((J+1)*H) := by
    exact_mod_cast Nat.mul_le_mul_left v hr
  rw [e] at hb'
  by_contra! hn
  nlinarith [mul_nonneg (Int.natCast_nonneg G) (neg_nonpos.mp hn)]

lemma support {G H s u v : ℕ} {t : ℤ}
    (hg : G ∣ v^2) (e : (s:ℤ)= -((u:ℤ)*H+(v:ℤ)*t)) :
    ∀ p, p.Prime → p ∣ G → p ∣ H → p ∣ s := by
  intro p hp hd hh
  have hv : p ∣ v := hp.dvd_of_dvd_pow (dvd_trans hd hg)
  have h : (p:ℤ) ∣ (s:ℤ) := by
    rw [e]
    apply dvd_neg.mpr
    exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast hh) _)
      (dvd_mul_of_dvd_left (by exact_mod_cast hv) _)
  exact_mod_cast h

theorem Data.lift (d : Data) (hd : d.ok) {H : ℕ} (hH : cutoff d.J d.G ≤ H) :
    PositiveFour (d.m*H^6) := by
  unfold ok at hd
  dsimp only at hd
  obtain ⟨hg,hv,hs,hcf,hx,hy,hz,h0,h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true hd
  have hf : Full 3 (Nat.gcd d.F d.G) := by
    rw [hcf]
    exact full_mul (full_mul (full_pow _ _)
      (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _)))
      (full_of_le_full _ _ (by decide : 3≤5) (full_pow _ _))
  obtain ⟨W,hW,hl,hr,he,hf'⟩ := pick d.J hg hf hH
  obtain ⟨t,ht⟩ := modEq_iff_dvd.mp he.symm
  push_cast at ht
  have e : (W:ℤ)=(d.F:ℤ)*H+(d.G:ℤ)*t := by omega
  have hh : 0<H := lt_of_lt_of_le (by unfold cutoff;positivity) hH
  have hp := positive_s hh hs hr e
  let s := (-((d.u:ℤ)*H+(d.v:ℤ)*t)).toNat
  have es : (s:ℤ)= -((d.u:ℤ)*H+(d.v:ℤ)*t) := Int.toNat_of_nonneg hp.le
  have hsp : 0<s := by omega
  have hsl := hf' s (support hv es)
  have hl' : ((d.J:ℤ)-d.F)*H≤(d.G:ℤ)*t := by
    rw [sub_mul];omega
  have hr' : (d.G:ℤ)*t≤((d.J:ℤ)-d.F+1)*H := by
    have hr0 : (W:ℤ)≤((d.J:ℤ)+1)*H := by exact_mod_cast hr
    linarith
  obtain ⟨px,fx,ex⟩ := val_check _ hx (by exact_mod_cast hg) (by exact_mod_cast hh) hl' hr'
  obtain ⟨py,fy,ey⟩ := val_check _ hy (by exact_mod_cast hg) (by exact_mod_cast hh) hl' hr'
  obtain ⟨pz,fz,ez⟩ := val_check _ hz (by exact_mod_cast hg) (by exact_mod_cast hh) hl' hr'
  refine ⟨_,_,_,s^5*W,px,py,pz,by positivity,fx,fy,fz,hsl,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [ex,ey,ez,es,e,Row.expand,Row.expand,Row.expand,last_eq,eval_add,eval_add,eval_add]
  change eval6 d.coeff H t=(d.m:ℤ)*H^6
  simp [eval6,h0,h1,h2,h3,h4,h5,h6]

#print axioms val_check
#print axioms last_eq
#print axioms positive_s
#print axioms support
#print axioms Data.lift
end Erdos1107.Flex.Contact
