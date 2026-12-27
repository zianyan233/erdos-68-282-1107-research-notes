import FlexScale
import FlexArc
import FlexHeight
/-! AI：任意五次幂除数的有限阈值，无素因子或稠密除数条件。 -/
namespace Erdos1107.Flex
open Nat

theorem fixed_parameter {H m j T : ℕ} (hH : 0<H) (hm : 0<m)
    (hj : j%2=1) (hal : Align j H m) (ha : Avoid j m) (ht : height j≤T)
    (hn : H*T≤m) (hu : T^24*m^3≤H^5) : PositiveFour (H^5*m) := by
  have j0 : 0<j := by omega
  obtain ⟨ht0,hbt,hbt',hw⟩ := height_info (m:=m) j0 ht
  obtain ⟨p,hp,h5,hpb,hps⟩ := bprime hj
  have hpm : ¬ p ∣ m := fun h => (ha p hp (by omega) h).2 hpb
  have hpt : p≤T := (Nat.le_of_dvd (Nat.succ_pos _) hpb).trans hbt
  have hb := Bpos j0 m
  have hpB : p ∣ B j m := (BdP hp).mpr hps
  obtain ⟨a,h1,h2⟩ := choose_scale hp.one_lt hpt hH hn
  let D := p^a
  let k := H*D
  have hd : 0<D := Nat.pow_pos hp.pos
  have hd2 : ¬2 ∣ D := fun h => (show 2≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h))
  have hkp : 0<k := Nat.mul_pos hH hd
  obtain ⟨hmD,hk⟩ := scale_facts ht0 hm hu h1 h2
  have h40 : 40≤k := by
    have h3 : 40^3≤T^8 := (show 40^3≤100^8 by decide).trans (Nat.pow_le_pow_left ht0 _)
    exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      ((h3.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))).trans hk)
  obtain ⟨l,hl,hl',he⟩ := entrance j k
  let U := m-base j m H D (l+1)
  have h0 : 2*base j m H D (l+1) ≤ m := base_small hkp hl hw h1
  have hmU : m ≤ 2*U := by unfold U; omega
  have hm' : m = U+base j m H D (l+1) := by unfold U; omega
  have hmB : m ≡ U+w j m*F j*H*D^6 [MOD B j m] :=
    (show m ≡ U+base j m H D (l+1) [MOD B j m] by rw [←hm']).trans
      ((base_mod _ _ _ _ _).add_left U)
  have hPU : ¬p ∣ U := by
    have hwp := w_contains hp (by omega) (Spos j0) hps hpm
    intro h
    exact hpm ((hmB.dvd_iff hpB).mpr (dvd_add h (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hwp _) _) _)))
  have hpD (q : ℕ) (hq : q.Prime) (_ : q ∣ B j m) (h : q ∣ D) : ¬q ∣ m := by
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    exact eq.symm ▸ hpm
  have hsh := shared hj ha hal hd2 hpD hmB
  obtain ⟨A,Q,z,hA,hA',hQ,hQ',hz⟩ :=
    tail_seed hp h5 hb hpB hPU (Bd8 hj m) hsh (a*5)
  rw [pow_mul] at hz
  have hseed := seed_size ht0 hA' hbt' hQ' hmD hmU
  have hwin := window_size ht0 (hA'.trans hbt') hQ' hk (show U≤m from Nat.sub_le _ _)
  obtain ⟨t,r,ht',hf,hr,hr'⟩ :=
    hit_window hA (Nat.mul_pos hb (Nat.pow_pos hd)) hQ hseed hwin hz
  let v := l+1+r
  have hv : l<v := by unfold v; omega
  have hv' : 10*(v-l)≤k := by unfold v; change 40*r ≤ k at hr'; omega
  obtain ⟨hZ,hY⟩ := arc_bounds hkp hl' hv hv'
  apply assemble hj ha hH hA ht' hf (he _ hv) hZ hY
  change m = A*t^3+base j m H D (l+1+r)
  rw [base_step]
  change U=A*t^3+B j m*D^5*r at hr
  omega

def budget (m : ℕ) := height (8*6^m.primeFactors.card)

theorem arbitrary_fifth {H m : ℕ} (hH : 0<H) (hm : 0<m)
    (hn : H*budget m≤m) (hu : (budget m)^24*m^3≤H^5) : PositiveFour (H^5*m) := by
  obtain ⟨j,hj,hj',hal,ha⟩ := small_parameter H m hm
  have ht : height j ≤ budget m :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 (Nat.succ_le_succ hj)) _
  exact fixed_parameter hH hm hj' hal ha ht hn hu

theorem arbitrary_goal {H m : ℕ} (hH : 0<H) (hm : 0<m)
    (hn : H*budget m≤m) (hu : (budget m)^24*m^3≤H^5) : SumOfRPowerful 3 (H^5*m) :=
  positive_goal (arbitrary_fifth hH hm hn hu)

#print axioms fixed_parameter
#print axioms arbitrary_fifth
#print axioms arbitrary_goal
end Erdos1107.Flex
