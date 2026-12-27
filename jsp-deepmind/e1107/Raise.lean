import Local
import Mathlib.Tactic.Ring
namespace Erdos1107.Template
open Nat

lemma taylor (r x D : ℕ) :
    (x+D)^r ≡ x^r+r*x^(r-1)*D [MOD D^2] := by
  induction r with
  | zero => simp; rfl
  | succ r ih =>
    rw [_root_.pow_succ]
    apply (ih.mul_right (x+D)).trans
    have hh : r*x^(r-1)*x=r*x^r := by
      cases r with
      | zero => simp
      | succ r => rw [Nat.succ_sub_one,mul_assoc,←_root_.pow_succ]
    have he : (x^r+r*x^(r-1)*D)*(x+D) =
        x^r*x+(r+1)*x^r*D+D^2*(r*x^(r-1)) := by
      calc
        _ = x^r*x+(r*x^(r-1)*x+x^r)*D + D^2*(r*x^(r-1)) := by ring
        _ = _ := by rw [hh]; ring
    rw [he,Nat.succ_sub_one,_root_.pow_succ x r]
    have ht : D^2*(r*x^(r-1)) ≡ 0 [MOD D^2] :=
      modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)
    simpa only [add_zero] using ht.add_left (x^r*x+(r+1)*x^r*D)

lemma solve_linear {a p : ℕ} (h : a.Coprime p) (v : ℕ) :
    ∃ z, a*z ≡ v [MOD p] := by
  obtain ⟨t,ht,ht'⟩ := chineseRemainder h 0 1
  obtain ⟨k,rfl⟩ := modEq_zero_iff_dvd.mp ht
  refine ⟨k*v,?_⟩
  rw [←mul_assoc]
  simpa only [one_mul] using ht'.mul_right v

/-- h 为从导数中取出的公因子。 -/
lemma raise_one {r x p h M T n : ℕ} (hp : p.Prime) (hh : 0<h) (hm : 0<M)
    (hd : p ∣ M) (hx : x.Coprime p)
    (hs : ∃ s, r=h*s ∧ s.Coprime p) (ha : x^r+T ≡ n [MOD h^2*M]) :
    ∃ y, y.Coprime p ∧ y^r+T ≡ n [MOD h^2*(M*p)] := by
  obtain ⟨s,hs,hsp⟩ := hs
  have hm' : 0<h^2*M*p := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hh) hm) hp.pos
  obtain ⟨u,hu⟩ := mod_compl hm' (x^r+T) n
  have e : u ≡ 0 [MOD h^2*M] := by
    apply ModEq.add_left_cancel' (x^r+T)
    rw [add_zero]
    exact (hu.of_dvd (Nat.dvd_mul_right _ _)).trans ha.symm
  obtain ⟨v,rfl⟩ := modEq_zero_iff_dvd.mp e
  obtain ⟨z,hz⟩ := solve_linear (hsp.mul_left (hx.pow_left (r-1))) v
  let D := h*M*z
  have hd' : p ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  have hc : x+D ≡ x [MOD p] := by
    simpa only [add_zero] using (modEq_zero_iff_dvd.mpr hd').add_left x
  refine ⟨x+D,by unfold Nat.Coprime at *; rw [hc.gcd_eq];exact hx,?_⟩
  rw [←mul_assoc (h^2)]
  have hdiv : h^2*M*p ∣ D^2 := by
    obtain ⟨q,hq⟩ := hd
    refine ⟨q*z^2,?_⟩
    dsimp [D]
    rw [hq]
    ring
  apply ((taylor r x D).of_dvd hdiv |>.add_right T).trans
  have he : r*x^(r-1)*D = h^2*M*(s*x^(r-1)*z) := by
    dsimp [D]
    rw [hs]
    ring
  rw [he,add_right_comm]
  exact ((hz.mul_left' (h^2*M)).add_left _).trans hu

lemma lift_one {r p h M T n : ℕ} (hp : p.Prime) (hh : 0<h) (hm : 0<M)
    (hd : p ∣ M) (hs : ∃ s, r=h*s ∧ s.Coprime p)
    (ha : 1+T ≡ n [MOD h^2*M]) (a : ℕ) :
    ∃ y, y.Coprime p ∧ y^r+T ≡ n [MOD p^a] := by
  have h0 (k : ℕ) : ∃ y, y.Coprime p ∧ y^r+T ≡ n [MOD h^2*(M*p^k)] := by
    induction k with
    | zero => exact ⟨1,coprime_one_left _,by simpa using ha⟩
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      rw [_root_.pow_succ p k,←mul_assoc M]
      exact raise_one hp hh (Nat.mul_pos hm (Nat.pow_pos hp.pos)) (dvd_mul_of_dvd_left hd _)
        hx hs he
  obtain ⟨x,hx,he⟩ := h0 a
  exact ⟨x,hx,he.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_mul_left _ M) _)⟩

#print axioms lift_one
end Erdos1107.Template
