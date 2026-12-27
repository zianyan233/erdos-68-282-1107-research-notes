import ThreeQuotients
import Raise

/-! AF：在余商中二进提升一个立方，给三项构造补一个新的五次因子。 -/
namespace Erdos1107.CubeLift
open Nat Template ThreeQuotients

lemma dense_double {h : ℕ} (hp : 0<h) (hd : Dense h) (a : ℕ) :
    Dense (h*2^a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [_root_.pow_succ,←mul_assoc]
    have : 0<h*2^a := Nat.mul_pos hp (Nat.pow_pos (by decide))
    exact ih.extend (by omega)

/-- 若 t 是同一进程中立方不超过 u 的最后一根，余商 r 的立方至多 27u²。 -/
theorem gap {t u D r : ℕ} (hD : 0<D) (he : u=t^3+D*r) (hu : u<(t+D)^3) :
    r^3 ≤ 27*u^2 := by
  have hr : r ≤ 3*t^2+3*t*D+D^2 := by
    apply Nat.le_of_mul_le_mul_left _ hD
    nlinarith
  have h1 : r ≤ 3*(t+D)^2 := by nlinarith
  have h2 : r*(t+D) ≤ 3*u := by
    by_cases ht : t≤2*D
    · nlinarith [Nat.mul_le_mul_left r ht]
    · have e := Nat.mul_le_mul_left (t-2*D) hr
      rw [Nat.sub_mul,Nat.sub_mul] at e
      have e' := Nat.sub_add_cancel (Nat.mul_le_mul_right r (show 2*D≤t by omega))
      have e'' := Nat.sub_add_cancel (Nat.mul_le_mul_right (3*t^2+3*t*D+D^2)
          (show 2*D≤t by omega))
      nlinarith
  calc
    r^3 = r^2*r := by ring
    _ ≤ r^2*(3*(t+D)^2) := Nat.mul_le_mul_left _ h1
    _ = 3*(r*(t+D))^2 := by ring
    _ ≤ 3*(3*u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = _ := by ring

theorem shifted (u D z : ℕ) (hD : 0<D) (hu : D^3 ≤ u) (hz : z^3 ≡ u [MOD D]) :
    ∃ t r : ℕ, u=t^3+D*r ∧ r^3≤27*u^2 := by
  let P (t : ℕ) := t^3 ≤ u ∧ t^3 ≡ u [MOD D]
  let _ : DecidablePred P := fun t => by dsimp [P]; infer_instance
  let t := Nat.findGreatest P u
  have h0 : P (z%D) :=
    ⟨(Nat.pow_le_pow_left (Nat.mod_lt _ hD).le _).trans hu,
      ((Nat.mod_modEq z D).pow 3).trans hz⟩
  have ht : P t := Nat.findGreatest_spec (P:=P)
    ((Nat.le_self_pow (by decide : 3≠0) _).trans h0.1) h0
  have ht' : u<(t+D)^3 := by
    by_contra! h
    have he : t+D ≡ t [MOD D] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)).add_left t
    have e : t+D ≤ t := Nat.le_findGreatest (P:=P)
      ((Nat.le_self_pow (by decide : 3≠0) _).trans h) ⟨h,(he.pow 3).trans ht.2⟩
    omega
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' ht.1).mp ht.2
  have he : u=t^3+D*r := by omega
  exact ⟨t,r,he,gap hD he ht'⟩

theorem dyadic (u : ℕ) (ho : u%2=1) :
    ∃ a t r : ℕ, u=t^3+(2^a)^5*r ∧ r^3≤27*u^2 ∧ u < (2*2^a)^15 := by
  let a := Nat.log (2^15) u
  have he : ((2^a)^5)^3 ≤ u := by
    rw [←pow_mul,←pow_mul,show a*(5*3) = 15*a by ring,pow_mul]
    exact Nat.pow_log_le_self _ (by omega)
  have hu : u < (2*2^a)^15 := by
    rw [←_root_.pow_succ',←pow_mul,mul_comm, pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1<2^15) _
  obtain ⟨z,_,hz⟩ := lift_one (r:=3) (h:=1) (p:=2) (M:=2) (T:=0) (n:=u)
    Nat.prime_two (by decide) (by decide) dvd_rfl ⟨3,rfl,by decide⟩
    (by change 1%2=u%2;omega) (a*5)
  rw [add_zero,pow_mul] at hz
  obtain ⟨t,r,h1,h2⟩ := shifted u _ z (Nat.pow_pos (Nat.pow_pos (by decide))) he hz
  exact ⟨a,t,r,h1,h2,hu⟩

#print axioms dense_double
#print axioms gap
#print axioms shifted
#print axioms dyadic
end Erdos1107.CubeLift

