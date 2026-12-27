import MixedLift
/-! BE：余模与扭转的独立计账。构造的初始项和相邻空隙用同一个高度条件。 -/
namespace Erdos1107.Flex.Mixed
open Nat

theorem mixed_scale {K G Q m T D X : ℕ} (hT : 100≤T) (hm : 0<m)
    (he : K^5=G*Q) (hu : T^24*X^2*m^3≤G)
    (h1 : K*Q*T*D^6≤m) (h2 : m < K*Q*T^7*D^6) :
    T^14*X*D^15*Q^3≤m ∧ T^8*X*m^2≤(K*D)^3 := by
  have ht : 0<T := by omega
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) hm)
    calc
      _ ≤ ((T^14*X*D^15*Q^3)^2*m^3)*T := Nat.le_mul_of_pos_right _ ht
      _ = T^24*X^2*m^3*(Q^6*T^5*D^30) := by ring
      _ ≤ G*(Q^6*T^5*D^30) := Nat.mul_le_mul_right _ hu
      _ = (G*Q)*(Q^5*T^5*D^30) := by ring
      _ = (K*Q*T*D^6)^5 := by rw [← he];ring
      _ ≤ m^5 := Nat.pow_le_pow_left h1 _
      _ = m^2*m^3 := by ring
  · apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=7) ht)
    calc
      _ ≤ ((T^8*X*m^2)^2*T^7)*T := Nat.le_mul_of_pos_right _ ht
      _ = T^24*X^2*m^3*m := by ring
      _ ≤ G*(K*Q*T^7*D^6) := Nat.mul_le_mul hu h2.le
      _ = (G*Q)*(K*T^7*D^6) := by ring
      _ = ((K*D)^3)^2*T^7 := by rw [←he];ring

lemma mixed_size {A B Q R T X D m U : ℕ} (ht : 100≤T)
    (ha : A≤T*X) (hb : B≤T) (hr : R≤T)
    (hs : T^14*X*D^15*Q^3≤m) (hu : m≤2*U) :
    A*(B*D^5*Q*R)^3≤U := by
  have h1 : 2≤T^7 := by
    have := Nat.le_self_pow (by decide : 7≠0) T
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  calc
    _ ≤ T^7*(T*X*(T*D^5*Q*T)^3) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul ha (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)) hr) _))
    _ = T^14*X*D^15*Q^3 := by ring
    _ ≤ _ := hs.trans hu

lemma mixed_window {A R T X k m U : ℕ} (ht : 100≤T) (ha : A≤T*X) (hr : R≤T)
    (hs : T^8*X*m^2≤k^3) (hu : U≤m) :
    40^3*27*A*R^3*U^2≤k^3 := by
  have h1 : 40^3*27≤T^4 :=
    le_trans (by decide : (40:ℕ)^3*27≤100^4) (Nat.pow_le_pow_left ht _)
  calc
    _ ≤ T^4*(T*X)*T^3*m^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 ha)
        (Nat.pow_le_pow_left hr _)) (Nat.pow_le_pow_left hu _)
    _ = T^8*X*m^2 := by ring
    _ ≤ _ := hs

lemma mixed_small {j m K Q D T l : ℕ} (hk : 0<K*D) (hl : l≤j*(K*D))
    (hw : 2*w j m*(F j+S j*(j+1))≤T) (h1 : K*Q*T*D^6≤m) :
    2*(Q*base j m K D (l+1)) ≤ m := by
  have hv : l+1≤(j+1)*(K*D) := by rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ 2*(Q*(w j m*D^5*(F j*(K*D)+S j*((j+1)*(K*D))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ hv))))
    _ = K*Q*(2*w j m*(F j+S j*(j+1)))*D^6 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)).trans h1

lemma B9 (j m : ℕ) : 9∣B j m := by
  have hs : 3∣j*(j+1)*(2*j+1) := by
    have h : 3∣j ∨ 3∣j+1 ∨ 3∣2*j+1 := by
      rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with h|h|h
      · exact Or.inl ⟨j/3,by omega⟩
      · exact Or.inr (Or.inr ⟨2*(j/3)+1,by omega⟩)
      · exact Or.inr (Or.inl ⟨j/3+1,by omega⟩)
    rcases h with h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  obtain ⟨z,hz⟩ := hs
  unfold B S
  refine ⟨2*w j m*b j*(b j+1)*z,?_⟩
  calc
    _ = 6*w j m*b j*(b j+1)*(j*(j+1)*(2*j+1)) := by ring
    _ = _ := by rw [hz]; ring


theorem mixed_hit {A M Q U k z G : ℕ} (ha : 0<A) (hM : 0<M) (hQ : 0<Q)
    (hu : A*(M*Q)^3 ≤ U) (hk : 40^3*27*A*Q^3*U^2 ≤ k^3)
    (hz : ∀ t, t ≡ z [MOD M*Q] → A*t^3 ≡ U [MOD M] ∧ Full 3 (G*A*t^3)) :
    ∃ t r : ℕ, 0<t ∧ Full 3 (G*A*t^3) ∧ U=A*t^3+M*r ∧ 40*r≤k := by
  obtain ⟨t,ht,htz,htl,htu⟩ := last_root ha (Nat.mul_pos hM hQ) hu z
  obtain ⟨hte,hf⟩ := hz t htz
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' htl).mp hte
  have he : U=A*t^3+M*r := by omega
  refine ⟨t,r,ht,hf,he,?_⟩
  have hc := cubic_gap he htu
  have bound : M^3*(40*r)^3 ≤ M^3*k^3 := by
    calc
    _ = 40^3*(M*r)^3 := by ring
    _ ≤ 40^3*(27*A*(M*Q)^3*U^2) := Nat.mul_le_mul_left _ hc
    _ = M^3*(40^3*27*A*Q^3*U^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hk
  exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    (Nat.le_of_mul_le_mul_left bound (Nat.pow_pos hM))

theorem mixed_assemble {j m H D A t v G Q : ℕ} (heq : H^5=G*Q) (hG : 0<G) (hj : j%2=1) (ha : Avoid j m)
    (hA : 0<A) (ht : 0<t)
    (hf : Full 3 (G*A*t^3))
    (hx : ¬Test j (H*D) v)
    (hz : 2*(j+1)*(H*D)*v+4*v^2 < (j+1)^2*(H*D)^2)
    (hy : 4*v^2 < (2*j+1)^2*(H*D)^2+2*(2*j+1)*(H*D)*v)
    (he : m = A*t^3 + Q*(w j m*D^5*(F j*(H*D)+S j*v))) : PositiveFour (G*m) := by
  let k := H*D
  let x := 4*v^2+2*j*k*v-j^2*k^2
  let y := (2*j+1)^2*k^2+2*(2*j+1)*k*v-4*v^2
  let z := (j+1)^2*k^2-2*(j+1)*k*v-4*v^2
  have hp : 0<j := by omega
  have hx' : j^2*k^2 < 4*v^2 + 2*j*k*v := not_le.mp hx
  have xp : 0<x := Nat.sub_pos_of_lt hx'
  have yp : 0<y := Nat.sub_pos_of_lt hy
  have zp : 0<z := by unfold z k; omega
  have zd : 2 ∣ z := by
    have ev : 2 ∣ (j+1)^2*k^2 :=
      dvd_mul_of_dvd_left (dvd_pow (show 2 ∣ j+1 by omega) (by decide : 2≠0)) _
    exact Nat.dvd_sub (Nat.dvd_sub ev (by rw [show 2*(j+1)*k*v=2*((j+1)*k*v) by ring];
                                           exact dvd_mul_right _ _))
      (dvd_mul_of_dvd_left (by decide : 2∣4) _)
  obtain ⟨fx,fy,fz⟩ := three_full hj ha x y z zd
  have wp := wpos hp m
  have bp : 0<b j := by unfold b;omega
  refine ⟨_,_,_,_,?_,?_,?_,?_,fx,fy,fz,hf,?_⟩
  · positivity
  · positivity
  · positivity
  · positivity
  have eq :
      (b j+1)*x^3+y^3+b j*z^3 = k^5*(F j*k+S j*v) := by
    have hz1 : 2*(j+1)*k*v ≤ (j+1)^2*k^2 := by unfold k; omega
    have hz2 : 4*v^2 ≤ (j+1)^2*k^2-2*(j+1)*k*v := by unfold k; omega
    apply Int.ofNat_inj.mp
    unfold x y z
    have hy2 : 4*v^2 ≤ (2*j+1)^2*k^2+2*(2*j+1)*k*v := hy.le
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hx'.le,
        Nat.cast_sub hy2,Nat.cast_sub hz2,Nat.cast_sub hz1]
    push_cast
    exact linear_family j k v
  calc
    _ = w j m*((b j+1)*x^3+y^3+b j*z^3)+G*A*t^3 := by ring
    _ = G*(A*t^3+Q*(w j m*D^5*(F j*(H*D)+S j*v))) := by
      rw [eq]; unfold k
      rw [mul_pow H D,heq]
      ring
    _ = G*m := by rw [←he]

#print axioms mixed_scale
#print axioms mixed_size
#print axioms mixed_window
#print axioms mixed_small
#print axioms B9
#print axioms mixed_hit
#print axioms mixed_assemble
end Erdos1107.Flex.Mixed
