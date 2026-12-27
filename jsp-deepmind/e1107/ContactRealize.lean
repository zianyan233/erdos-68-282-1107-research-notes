import ContactTail
import FlexArc

/-! 四项按原文正整数定义还原。 -/
namespace Erdos1107.Contact
open Nat Filter
variable {n m N E F G' D Z H S B r s : ℕ} {k b : ℚ} {w : ZMod n}

lemma Clean.eval (c : Clean k b m E N) (hd : N ∣ Z) (H : ℕ) :
    Whole (x b H (-(Z:ℚ))) ∧ Whole (y k b H (-(Z:ℚ))) ∧
      Whole ((Z:ℚ)*(a k b*H+q k b*(-(Z:ℚ)))/E) := by
  obtain ⟨i,hi⟩ := c.kb.divides hd
  obtain ⟨j,hj⟩ := (c.bb.divides hd).powers (by decide : 2≠0)
  obtain ⟨l,hl⟩ := (c.db.divides hd).powers (by decide : 2≠0)
  obtain ⟨u,hu⟩ := c.ab.divides hd
  obtain ⟨v,hv⟩ := (c.qb.divides hd).powers (by decide : 2≠0)
  refine ⟨⟨(H:ℤ)^2-H*Z+j,?_⟩,⟨(H:ℤ)^2-i*H+l,?_⟩,⟨u*H-v,?_⟩⟩
  · push_cast
    rw [←hj]
    unfold x;ring
  · push_cast
    rw [←hi,←hl]
    unfold y d;ring
  · push_cast
    rw [←hu,←hv]
    ring

lemma first_cube (hr : Full 3 r) (hD : 0<D) (hR : 0<r) (z u : ℚ)
    (hu : u*(D:ℚ)^2=r) (hz : 0<z) (hw : Whole z) (he : Red (D^2) z 0) :
    ∃ a : ℕ, 0<a ∧ Full 3 a ∧ u*z^3=a := by
  obtain ⟨t,ht,het⟩ := hw.dense hz he
  refine ⟨r*D^4*t^3,by positivity,full_mul (full_mul hr
    (full_of_le_full _ _ (by decide : 3≤4) (full_pow _ _))) (full_pow _ _),?_⟩
  rw [het]
  push_cast
  rw [←hu];ring

lemma third_cube (hE : 0<E) (hB : 0<B) (hf : Full 3 B)
    (hC : C m k b*(E:ℚ)^3=B) (z H : ℚ) (hz : 0<z) (ha : 0<a k b*H+q k b*(-z))
    (hw : Whole (z*(a k b*H+q k b*(-z))/E)) :
    ∃ t : ℕ, 0<t ∧ Full 3 t ∧
      m*k/(a k b)^2*(-z)^3*(a k b*H+q k b*(-z))^3=t := by
  obtain ⟨j,hj,hej⟩ := hw.pos (div_pos (mul_pos hz ha) (by positivity))
  have h := (div_eq_iff (by positivity : (E:ℚ)≠0)).mp hej
  refine ⟨B*j^3,by positivity,full_mul hf (full_pow _ _),?_⟩
  push_cast
  rw [←hC,show C m k b= -((m:ℚ)*k/(a k b)^2) by unfold C;ring]
  calc
    _ = -((m:ℚ)*k/(a k b)^2)*(z*(a k b*H+q k b*(-z)))^3 := by ring
    _ = _ := by rw [h];ring

lemma last_eq (h : Scale n m E N F G' k b) (S H : ℕ) :
    (m:ℚ)*k*(-(↑(N*S):ℚ))^5*(L k b*H+G k b*(-(↑(N*S):ℚ))) =
      ↑(S^5*(F*H+G'*S)) := by
  push_cast
  rw [←h.left,←h.right]
  unfold P Q;ring

theorem realize (hn : n=D^2) (hD : 0<D) (hr : 0<r) (hs : 0<s)
    (fr : Full 3 r) (fs : Full 3 s) (hk : Red n k 1) (hb : Red n b (B₀ w))
    (er : (m:ℚ)*k/(k-1)*(D:ℚ)^2=r) (es : -(m:ℚ)/(k-1)*(D:ℚ)^2=s)
    (hsign : Signs k b) (hE : 0<E) (hB : 0<B) (hf : Full 3 B) (hC : C m k b*(E:ℚ)^3=B)
    (sc : Scale n m E N F G' k b) (hS : 0<S) (hH : 2*(N*S)≤H)
    (he : w*↑(N*S)= -(H:ZMod n)) (hw : Full 3 (S^5*(F*H+G'*S))) :
    Flex.PositiveFour (m*H^6) := by
  subst n
  have hN := sc.pos
  have hZ : (0:ℚ)<↑(N*S) := by positivity
  obtain ⟨hx,hy,ha⟩ := small_z (H:=H) hsign hZ (by exact_mod_cast hH)
  obtain ⟨wx,wy,wa⟩ := sc.clean.eval (dvd_mul_right N S) H
  obtain ⟨rx,ry⟩ := zero_roots hk hb H (N*S) he
  obtain ⟨i,hi,fi,ei⟩ := first_cube fr hD hr _ _ er hx wx rx
  obtain ⟨j,hj,fj,ej⟩ := first_cube fs hD hs _ _ es hy wy ry
  obtain ⟨l,hl,fl,el⟩ := third_cube hE hB hf hC _ _ hZ ha wa
  have hg : 0<G' := lt_of_lt_of_le (by positivity) sc.wide
  refine ⟨i,j,l,S^5*(F*H+G'*S),hi,hj,hl,by positivity,fi,fj,fl,hw,?_⟩
  have eq := contact (m:ℚ) k b (H:ℚ) (-↑(N*S)) (by linarith [hsign.k1]) hsign.ap.ne'
  rw [ei,ej,el,last_eq sc] at eq
  exact_mod_cast eq

#print axioms Clean.eval
#print axioms first_cube
#print axioms third_cube
#print axioms last_eq
#print axioms realize
end Erdos1107.Contact
