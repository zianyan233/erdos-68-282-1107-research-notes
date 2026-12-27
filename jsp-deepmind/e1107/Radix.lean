import Relay
/-! 替代数字：用光滑的单位代表填满各个数位，再乘回支撑的 r 次幂。 -/
namespace Erdos1107.Window
open Nat

def Coins (W m j : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ j ∧ (∀ z ∈ s, Smooth W z) ∧ s.sum = m

lemma Coins.scale {W m j b : ℕ} (hm : Coins W m j) (hb : Smooth W b) : Coins W (b*m) j := by
  obtain ⟨s,hs,hf,rfl⟩ := hm
  refine ⟨s.map (fun x => b*x), by simpa using hs, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hb.mul (hf x hx)
  · simpa using List.sum_map_mul_left s id b

lemma Coins.attach {W m j d : ℕ} (hm : Coins W m j) (hd : Smooth W d ∨ d=0) :
    Coins W (d+m) (j+1) := by
  obtain ⟨s,hs,hf,rfl⟩ := hm
  rcases hd with h|rfl
  · refine ⟨d::s,by simpa using hs,?_,by simp⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h
    · exact hf _ hz
  · exact ⟨s,by omega,hf,by simp⟩

lemma Coins.pay {W m j : ℕ} (hm : Coins W m j) (hw : 0<W) (r : ℕ) :
    Paid r (W^r*m) j := by
  obtain ⟨s,hs,hf,rfl⟩ := hm
  refine ⟨s.map (fun x => W^r*x),by simpa using hs,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact ⟨Nat.mul_pos (Nat.pow_pos hw) (hf x hx).1,(hf x hx).full r⟩
  · simpa using List.sum_map_mul_left s id (W^r)

lemma binary_coins {W k m : ℕ} (he : 2 ∣ W) (hm : m<2^k) : Coins W m k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hm
    exact ⟨[],by simp,by simp,by simp; omega⟩
  | succ k ih =>
    rw [_root_.pow_succ] at hm
    have h : m/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr hm
    have e : Smooth W (m%2) ∨ m%2=0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h|h
      · exact Or.inr h
      · exact Or.inl (h.symm ▸ (Smooth.of_dvd (by decide : 0<1) (one_dvd W)))
    have t := ((ih h).scale (Smooth.of_dvd (by decide) he)).attach e
    rw [Nat.mod_add_div] at t
    exact t

lemma lift_unit {x b B : ℕ} (hb : 0<B) (hx : x.Coprime b) :
    ∃ v, v.Coprime B ∧ v ≡ x [MOD b] := by
  obtain ⟨z,_,_,hz⟩ := avoid hb (fun p => if p∣x then 1 else 0)
  refine ⟨x+b*z, Nat.coprime_of_dvd ?_, ?_⟩
  · intro p hp hpd hpb
    have he := hz p hp hpb
    by_cases h : p∣x
    · rw [ite_eq_left h] at he
      have h' : p∣b*z := (Nat.dvd_add_right h).mp hpd
      rcases hp.dvd_mul.mp h' with d|d
      · have one := Nat.dvd_gcd h d
        rw [hx.gcd_eq_one] at one
        exact hp.not_dvd_one one
      · exact hp.not_dvd_one ((he.dvd_iff (dvd_refl p)).mp d)
    · rw [ite_eq_right h] at he
      have h' : p∣b*z := dvd_mul_of_dvd_right (modEq_zero_iff_dvd.mp he) b
      exact h ((Nat.dvd_add_left h').mp hpd)
  · exact (Nat.modEq_iff_dvd' (Nat.le_add_right x (b*z))).mpr (by simp) |>.symm

structure Alphabet (W B k : ℕ) : Prop where
  positive : 0<W
  even : 2 ∣ W
  base : 1<B
  supp : Smooth W B
  units : ∀ x, x.Coprime B → ∃ u, Smooth W u ∧ B*u ≤ 2^k ∧ u ≡ x [MOD B]

theorem Alphabet.all {W B k : ℕ} (h : Alphabet W B k) (m : ℕ) :
    ∃ z, Smooth W z ∧ z ≤ 2^k ∧ z ≡ m [MOD B] := by
  let d := B.gcd m
  have hb := h.supp.1
  have hd : 0<d := Nat.gcd_pos_of_pos_left m hb
  have hdB : d∣B := Nat.gcd_dvd_left _ _
  have hdm : d∣m := Nat.gcd_dvd_right _ _
  have hc : (m/d).Coprime (B/d) := (Nat.coprime_div_gcd_div_gcd hd).symm
  obtain ⟨x,hx,ex⟩ := lift_unit hb hc
  obtain ⟨u,hu,lu,eu⟩ := h.units x hx
  have sd : Smooth W d := ⟨hd,fun p hp pd => h.supp.2 p hp (pd.trans hdB)⟩
  have e := (((eu.of_dvd (Nat.div_dvd_of_dvd hdB)).trans ex).mul_left' d)
  rw [Nat.mul_div_cancel' hdB,Nat.mul_div_cancel' hdm] at e
  exact ⟨d*u,sd.mul hu,(Nat.mul_le_mul_right _ (Nat.le_of_dvd hb hdB)).trans lu,e⟩

theorem Alphabet.expand {W B k : ℕ} (h : Alphabet W B k) {j m : ℕ}
    (hm : m < B^j*2^k) : Coins W m (j+k) := by
  induction j generalizing m with
  | zero =>
    simp only [pow_zero,one_mul] at hm
    simpa using binary_coins h.even hm
  | succ j ih =>
    by_cases small : m<2^k
    · obtain ⟨s,hs,hf,e⟩ := binary_coins h.even small
      exact ⟨s,by omega,hf,e⟩
    obtain ⟨z,hz,lz,ez⟩ := h.all m
    obtain ⟨u,e⟩ := (Nat.modEq_iff_dvd' (show z ≤ m by omega)).mp ez
    have he : m=z+B*u := by omega
    rw [_root_.pow_succ',mul_assoc] at hm
    have lt : u < B^j*2^k := Nat.lt_of_mul_lt_mul_left
      ((show B*u≤m by omega).trans_lt hm)
    rw [he,show j+1+k=j+k+1 by omega]
    exact ((ih lt).scale h.supp).attach (Or.inl hz)

theorem Alphabet.channel {W B k : ℕ} (h : Alphabet W B k) {b m j : ℕ}
    (hb : b ≤ B) (hm : m < b^j) (r : ℕ) : Paid r (W^r*m) (j+k) := by
  have lt : m < B^j*2^k := hm.trans_le ((Nat.pow_le_pow_left hb j).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  exact (h.expand lt).pay h.positive r

#print axioms lift_unit
#print axioms Alphabet.all
#print axioms Alphabet.expand
#print axioms Alphabet.channel
end Erdos1107.Window
