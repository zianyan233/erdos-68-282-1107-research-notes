import MixedScale

/-! BE：三、四、五重混合的无例外尺度。 -/
namespace Erdos1107.Flex.Mixed
open Nat

theorem mixed_fixed {K G Q X m j T : ℕ} (hK : 0<K) (hG : 0<G) (hQ : 0<Q) (hm : 0<m)
    (hf : Full 3 G) (heq : K^5=G*Q) (hc : m.Coprime Q)
    (hj : j%2=1) (hal : Align j (K*Q) m) (ha : Avoid j m) (ht : height j≤T)
    (hCT : cost (B j m) Q≤T) (hX : 0<X) (hTw : twists (B j m) Q X)
    (hn : K*Q*T≤m) (hu : T^24*X^2*m^3≤G) : PositiveFour (G*m) := by
  have j0 : 0<j := by omega
  obtain ⟨ht0,hbt,hbt',hw⟩ := height_info (m:=m) j0 ht
  obtain ⟨p,hp,h5,hpb,hps⟩ := bprime hj
  have hpm : ¬ p ∣ m := fun h => (ha p hp (by omega) h).2 hpb
  have hpt : p≤T := (Nat.le_of_dvd (Nat.succ_pos _) hpb).trans hbt
  have hb := Bpos j0 m
  have hpB : p ∣ B j m := (BdP hp).mpr hps
  obtain ⟨a,h1,h2⟩ := choose_scale hp.one_lt hpt (Nat.mul_pos hK hQ) hn
  let D := p^a
  let k := K*D
  have hd : 0<D := Nat.pow_pos hp.pos
  have hd2 : ¬2 ∣ D := fun h => (show 2≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h))
  have hkp : 0<k := Nat.mul_pos hK hd
  obtain ⟨hmD,hk⟩ := mixed_scale ht0 hm heq hu h1 h2
  have h40 : 40≤k := by
    have h3 : 40^3≤T^8 := (show 40^3≤100^8 by decide).trans (Nat.pow_le_pow_left ht0 _)
    exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      ((h3.trans ((Nat.le_mul_of_pos_right _ hX).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm)))).trans hk)
  obtain ⟨l,hl,hl',he⟩ := entrance j k
  let U := m-Q*base j m K D (l+1)
  have h0 : 2*(Q*base j m K D (l+1)) ≤ m := mixed_small hkp hl hw h1
  have hmU : m ≤ 2*U := by unfold U; omega
  have hm' : m = U+Q*base j m K D (l+1) := by unfold U; omega
  have hU : U.Coprime Q := by
    have eq : m ≡ U [MOD Q] := by
      simpa only [←hm',add_zero] using
        (modEq_zero_iff_dvd.mpr (dvd_mul_right Q (base j m K D (l+1)))).add_left U
    unfold Nat.Coprime at *
    exact eq.gcd_eq ▸ hc
  have hmB : m ≡ U+w j m*F j*(K*Q)*D^6 [MOD B j m] := by
    calc
      _ ≡ U+Q*base j m K D (l+1) [MOD B j m] := by rw [←hm']
      _ ≡ U+Q*(w j m*F j*K*D^6) [MOD B j m] :=
        ((base_mod _ _ _ _ _).mul_left Q).add_left U
      _ = _ := by ring
  have hPU : ¬p ∣ U := by
    have hwp := w_contains hp (by omega) (Spos j0) hps hpm
    intro h
    exact hpm ((hmB.dvd_iff hpB).mpr (dvd_add h (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hwp _) _) _)))
  have hpD (q : ℕ) (hq : q.Prime) (_ : q ∣ B j m) (h : q ∣ D) : ¬q ∣ m := by
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    exact eq.symm ▸ hpm
  have hsh := shared hj ha hal hd2 hpD hmB
  obtain ⟨A,R,z,hA,hA',hR,hR',hz⟩ :=
    mixed_seed hp h5 hb hpB hPU (Bd8 hj m) hG hf heq hQ (B9 _ _) hTw hU hsh (a*5)
  rw [pow_mul] at hz
  have haT := hA'.trans (Nat.mul_le_mul_right X hCT)
  have hrT := hR'.trans hCT
  have hseed := mixed_size ht0 haT hbt' hrT hmD hmU
  have hwin := mixed_window ht0 haT hrT hk (show U≤m from Nat.sub_le _ _)
  obtain ⟨t,r,ht',hf',hr,hr'⟩ :=
    mixed_hit hA (Nat.mul_pos (Nat.mul_pos hb (Nat.pow_pos hd)) hQ) hR hseed hwin hz
  let v := l+1+r
  have hv : l<v := by unfold v; omega
  have hv' : 10*(v-l)≤k := by unfold v; change 40*r ≤ k at hr'; omega
  obtain ⟨hZ,hY⟩ := arc_bounds hkp hl' hv hv'
  apply mixed_assemble heq hG hj ha hA ht' hf' (he _ hv) hZ hY
  change m = A*t^3+Q*base j m K D (l+1+r)
  rw [base_step]
  change U=A*t^3+B j m*D^5*Q*r at hr
  calc
    m = U+Q*base j m K D (l+1) := hm'
    _ = _ := by rw [hr];ring

def fee (m Q : ℕ) := cost (budget m) Q

lemma budget_le (m Q : ℕ) : budget m ≤ fee m Q := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=Q.primeFactors.card)
    (by decide : 0<6)))
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans (Nat.le_mul_of_pos_left _ (by decide))

lemma cost_mono {A B Q : ℕ} (h : A≤B) : cost A Q≤cost B Q :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem with_twists {K G Q X m : ℕ} (hK : 0<K) (hG : 0<G) (hQ : 0<Q) (hm : 0<m)
    (hf : Full 3 G) (heq : K^5=G*Q) (hc : m.Coprime Q)
    (hX : 0<X) (hTw : ∀ b : ℕ, 0<b → b≤budget m → 9∣b → twists b Q X)
    (hn : K*Q*fee m Q≤m) (hu : (fee m Q)^24*X^2*m^3≤G) : PositiveFour (G*m) := by
  obtain ⟨j,hj,hj',hal,ha⟩ := small_parameter (K*Q) m hm
  have ht : height j ≤ budget m :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 (Nat.succ_le_succ hj)) _
  have hb := (height_info (m:=m) (by omega : 0<j) ht).2.2.1
  have he := hTw _ (Bpos (by omega) m) hb (B9 _ _)
  exact mixed_fixed hK hG hQ hm hf heq hc hj' hal ha (ht.trans (budget_le m Q))
    (cost_mono hb) hX he hn hu

theorem tame_mixed {K G Q m : ℕ} (hK : 0<K) (hG : 0<G) (hQ : 0<Q) (hm : 0<m)
    (hf : Full 3 G) (heq : K^5=G*Q) (hc : m.Coprime Q) (hi : tame Q)
    (hn : K*Q*fee m Q≤m) (hu : (fee m Q)^24*m^3≤G) : PositiveFour (G*m) := by
  apply with_twists hK hG hQ hm hf heq hc (by decide : 0<1) _ hn
  · simpa using hu
  · exact fun _ _ _ h9 => tame_twists ((by decide : 3∣9).trans h9) hi

#print axioms mixed_fixed
#print axioms budget_le
#print axioms with_twists
#print axioms tame_mixed
end Erdos1107.Flex.Mixed
