import ContactLocal

/-! 把第三个权独立变成三重数，其余有理数统一清分母。 -/
namespace Erdos1107.Contact
open Nat

def Whole (z : ℚ) : Prop := ∃ a : ℤ, z=a
def Fits (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, 0<N ∧ N.Coprime n ∧ ∀ M : ℕ, N ∣ M → P M

variable {n D N : ℕ} {s t : ℚ} {w : ZMod n}

lemma Whole.pos (h : Whole s) (hs : 0<s) : ∃ a : ℕ, 0<a ∧ s=a := by
  obtain ⟨a,ha⟩ := h
  rw [ha] at hs
  have hp : 0<a := by exact_mod_cast hs
  exact ⟨a.toNat,by omega,ha.trans (by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)⟩

lemma Whole.mul (h : Whole s) (a : ℕ) : Whole (s*a) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b*a,by push_cast;rfl⟩

lemma Whole.powers (h : Whole (s*N)) {r : ℕ} (hr : r≠0) : Whole (s*(N:ℚ)^r) := by
  obtain ⟨j,hj⟩ := (dvd_pow_self N hr : N ∣ N^r)
  have h' : (N:ℚ)^r=N*(j:ℚ) := by exact_mod_cast hj
  rw [h',←mul_assoc]
  exact h.mul _

lemma Whole.divides (h : Whole (s*N)) (hd : N ∣ D) : Whole (s*D) := by
  obtain ⟨d,rfl⟩ := hd
  rw [Nat.cast_mul,←mul_assoc]
  exact h.mul d

lemma Whole.dense (h : Whole s) (hs : 0<s) (e : Red n s 0) :
    ∃ a : ℕ, 0<a ∧ s=(n:ℚ)*a := by
  obtain ⟨a,ha,ea⟩ := h.pos hs
  have he : (a:ZMod n)=0 := (Red.nat a).unique (ea ▸ e)
  obtain ⟨b,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
  exact ⟨b,Nat.pos_of_mul_pos_left ha,ea.trans (Nat.cast_mul _ _)⟩

lemma Fits.and {P Q : ℕ → Prop} (hp : Fits n P) (hq : Fits n Q) :
    Fits n fun M => P M ∧ Q M := by
  obtain ⟨a,ha,ua,pa⟩ := hp
  obtain ⟨b,hb,ub,pb⟩ := hq
  refine ⟨a*b,by positivity,ua.mul_left ub,fun m hm => ⟨pa m ?_,pb m ?_⟩⟩
  · exact (dvd_mul_right _ _).trans hm
  · exact (dvd_mul_left _ _).trans hm

lemma Red.fits (h : Red n s w) : Fits n (fun N => Whole (s*N)) := by
  obtain ⟨b,hb,hc,a,he⟩ := h.clear
  exact ⟨b,hb,hc,fun _ hd => Whole.divides ⟨a,he⟩ hd⟩

lemma cube_weight (h : Red n s w) (hw : IsUnit w) (hs : 0<s) :
    ∃ E B : ℕ, 0<E ∧ E.Coprime n ∧ 0<B ∧ Full 3 B ∧ s*(E:ℚ)^3=B := by
  obtain ⟨b,hb,hc,a,he⟩ := h.clear
  obtain ⟨A,hA,hA'⟩ := Whole.pos (s:=s*b) ⟨a,he⟩ (by positivity)
  have hu : A.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime]
    rw [(Red.nat A).unique (hA' ▸ h.mul (Red.nat b))]
    exact hw.mul ((ZMod.isUnit_iff_coprime _ _).mpr hc)
  refine ⟨A*b^2,A^4*b^5,by positivity,hu.mul_left (hc.pow_left 2),by positivity,
    full_mul (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _))
      (full_of_le_full _ _ (by decide : 3≤5) (full_pow _ _)),?_⟩
  push_cast
  linear_combination (A:ℚ)^3*b^5*hA'

structure Clean (k b : ℚ) (m E N : ℕ) : Prop where
  kb : Whole (k*N)
  bb : Whole (b*N)
  db : Whole (d k b*N)
  ab : Whole (a k b/E*N)
  qb : Whole (q k b/E*N)
  pb : Whole (P m k b*N)
  gb : Whole (Q m k b*N)

lemma clean_scale {m E : ℕ} {k b : ℚ} {v l g : ZMod n} (hk : Red n k 1)
    (hb : Red n b v) (hp : Red n (P m k b) l) (hg : Red n (Q m k b) g)
    (he : 0<E) (hu : E.Coprime n) : Fits n (Clean k b m E) := by
  obtain ⟨hd,ha,hq,_⟩ := simple_coeff hk hb
  have hi := (Red.nat (n:=n) E).inv (by positivity) ((ZMod.isUnit_iff_coprime _ _).mpr hu)
  have h := hk.fits.and (hb.fits.and (hd.fits.and ((ha.mul hi).fits.and
    ((hq.mul hi).fits.and (hp.fits.and hg.fits)))))
  obtain ⟨N,hn,hc,h'⟩ := h
  refine ⟨N,hn,hc,?_⟩
  intro M hM
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h' M hM
  exact ⟨h1,h2,h3,by rw [div_eq_mul_inv];exact h4,by rw [div_eq_mul_inv];exact h5,h6,h7⟩

#print axioms Whole.dense
#print axioms Red.fits
#print axioms cube_weight
#print axioms clean_scale
end Erdos1107.Contact
