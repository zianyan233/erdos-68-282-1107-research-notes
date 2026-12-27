import TemplateCore
import Mathlib.Tactic.Linarith

/-! L: 完全显式的 r² 张局部模板，不用 Dirichlet 定理。 -/
namespace Erdos1107.Template
open Nat

lemma Good.mul {r a b : ℕ} (ha : Good r a) (hb : Good r b) : Good r (a*b) := by
  intro p pp h
  rcases pp.dvd_mul.mp h with hp|hp
  · exact ha p pp hp
  · exact hb p pp hp

lemma Good.pow {r a : ℕ} (ha : Good r a) (k : ℕ) : Good r (a^k) :=
  fun p pp h => ha p pp (pp.dvd_of_dvd_pow h)

lemma three_good {r : ℕ} (hr : 3≤r) {j : ℕ} (hj : 0<j) (hk : j≤3) :
    Good r (j*r-1) := by
  intro p pp hp h
  have h0 : 0<j*r := Nat.mul_pos hj (by omega)
  have hp1 : 0<p-1 := by have := pp.one_lt; omega
  have hpr := Nat.le_of_dvd hp1 h
  obtain ⟨u,hu⟩ := hp
  have hu0 : 0<u := by
    by_contra! hz
    have he : u=0 := by omega
    have := Nat.le_mul_of_pos_left r hj
    rw [he,mul_zero] at hu; omega
  have hu3 : u<j := by
    by_contra! hu'
    have e := Nat.mul_le_mul (by omega : r≤p) hu'
    rw [Nat.mul_comm r j,←hu] at e
    omega
  have hd : r ∣ u+1 := by
    have e : (p-1)*u+(u+1)=j*r := by
      have e' : (p-1)*u+u=p*u := by rw [←Nat.succ_mul,show (p-1).succ=p by omega]
      omega
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h u)).mpr
      (by rw [e]; exact Nat.dvd_mul_left _ _)
  have hru := Nat.le_of_dvd (Nat.succ_pos u) hd
  have hr3 : r=3 := by omega
  have he3 : j=3 := by omega
  have hu2 : u=2 := by omega
  rw [hr3,he3,hu2] at hu
  have he4 : p=4 := by omega
  subst p
  exact (by decide : ¬Nat.Prime 4) pp

def lo (r i : ℕ) := (r-1)^(2*r+1-i)*(2*r-1)^i
def hi (r j : ℕ) := ((2*r-1)^2)^(r-j)*((r-1)*(3*r-1))^j
def tab (r i j : ℕ) := lo r i*hi r j

lemma tab_good {r : ℕ} (hr : 3≤r) (i j : ℕ) : Good r (tab r i j) := by
  have h1 : Good r (r-1) := by simpa using three_good hr (j:=1) (by decide) (by decide)
  have h2 := three_good hr (j:=2) (by decide) (by decide)
  have h3 := three_good hr (j:=3) (by decide) (by decide)
  exact ((h1.pow _).mul (h2.pow _)).mul (((h2.pow 2).pow _).mul ((h1.mul h3).pow _))

lemma sm1 {r a : ℕ} (ha : a+1 ≡ 0 [MOD r]) : a^2 ≡ 1 [MOD r] := by
  have t := ha.mul_right a
  rw [add_mul,one_mul,zero_mul,←_root_.pow_two] at t
  apply ModEq.add_right_cancel' a
  rw [add_comm 1 a]
  exact t.trans ha.symm

lemma shift1 {r : ℕ} (hr : 3≤r) : r-1+1 ≡ 0 [MOD r] := by
  rw [Nat.sub_add_cancel (by omega : 1≤r)]
  exact modEq_zero_iff_dvd.mpr (dvd_refl _)

lemma shift2 {r : ℕ} (hr : 3≤r) : 2*r-1 ≡ r-1 [MOD r] := by
  rw [show 2*r-1=r-1+r by omega]
  exact Nat.add_modEq_right

lemma cc {r : ℕ} (hr : 3≤r) : (r-1)*(3*r-1)+r^2=(2*r-1)^2 := by
  have h1 : 1≤r := by omega
  have h2 : 1≤2*r := by omega
  have h3 : 1≤3*r := by omega
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_pow,Int.natCast_mul]
  rw [Int.natCast_sub h1,Int.natCast_sub h3,Int.natCast_sub h2]
  simp only [Int.natCast_mul]
  ring

lemma hi2 {r j : ℕ} (hr : 3≤r) (_hj : j≤r) : hi r j ≡ 1 [MOD r] := by
  have h2 := ((shift2 hr).pow 2).trans (sm1 (shift1 hr))
  have h3 : (r-1)*(3*r-1) ≡ 1 [MOD r] := by
    have hd : r^2 ≡ 0 [MOD r] := modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by decide))
    have he := hd.add_left ((r-1)*(3*r-1))
    rw [cc hr,add_zero] at he
    exact he.symm.trans h2
  simpa only [hi,one_pow,one_mul] using (h2.pow (r-j)).mul (h3.pow j)

lemma lo2 {r i : ℕ} (hr : 3≤r) (hi : i≤r) : lo r i ≡ r-1 [MOD r] := by
  unfold lo
  refine (((shift2 hr).pow i).mul_left _).trans ?_
  rw [←pow_add,Nat.sub_add_cancel (by omega : i≤2*r+1),_root_.pow_succ,
      pow_mul]
  simpa only [one_pow,one_mul] using ((sm1 (shift1 hr)).pow r).mul_right (r-1)

lemma first_step {r i : ℕ} (hr : 3≤r) (hi' : i<r) :
    tab r (i+1) 0 ≡ tab r i 0+r [MOD r*r] := by
  let a := (r-1)^(2*r-i)*(2*r-1)^i * hi r 0
  have ha : a ≡ 1 [MOD r] := by
    have e := (((shift2 hr).pow i).mul_left ((r-1)^(2*r-i))).mul (hi2 hr (Nat.zero_le r))
    rw [←pow_add,Nat.sub_add_cancel (by omega : i≤2*r),pow_mul,mul_one] at e
    exact e.trans (by simpa only [one_pow] using (sm1 (shift1 hr)).pow r)
  have eq : tab r (i+1) 0=tab r i 0+r*a := by
    unfold tab lo
    dsimp only [a]
    rw [show 2*r+1-(i+1)=2*r-i by omega,show 2*r+1-i=(2*r-i)+1 by omega,
        _root_.pow_succ (2*r-1) i,_root_.pow_succ (r-1) (2*r-i),show 2*r-1=r-1+r by omega]
    ring
  rw [eq]
  simpa only [mul_one] using (ha.mul_left' r).add_left (tab r i 0)

lemma second_step {r i j : ℕ} (hr : 3≤r) (hi' : i≤r) (hj : j<r) :
    tab r i (j+1) ≡ tab r i j+r^2 [MOD r^2*r] := by
  let a := lo r i * (((2*r-1)^2)^(r-(j+1))*((r-1)*(3*r-1))^j)
  have ha : a+1 ≡ 0 [MOD r] := by
    have h2 := ((shift2 hr).pow 2).trans (sm1 (shift1 hr))
    have h3 : (r-1)*(3*r-1) ≡ 1 [MOD r] := by
      have hd : r^2 ≡ 0 [MOD r] := modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by decide))
      have he := hd.add_left ((r-1)*(3*r-1))
      rw [cc hr,add_zero] at he
      exact he.symm.trans h2
    have e := ((lo2 hr hi').mul ((h2.pow (r-(j+1))).mul (h3.pow j))).add_right 1
    simp only [one_pow,mul_one] at e
    exact e.trans (shift1 hr)
  have eq : tab r i j=tab r i (j+1)+r^2*a := by
    unfold tab hi
    dsimp only [a]
    rw [show r-j=r-(j+1)+1 by omega,_root_.pow_succ ((2*r-1)^2) (r-(j+1)),
      _root_.pow_succ ((r-1)*(3*r-1)) j,←cc hr]
    ring
  have he := (ha.mul_left' (r^2)).add_left (tab r i (j+1))
  rw [mul_add,mul_one,mul_zero,add_zero,←add_assoc,←eq] at he
  exact he.symm

lemma fill {r Q : ℕ} (hr : 0<r) (hh : 0<Q) (f : ℕ → ℕ)
    (hf : ∀ i, i<r → f (i+1) ≡ f i+Q [MOD Q*r])
    (n : ℕ) (he : f 0 ≡ n [MOD Q]) :
    ∃ i, i<r ∧ f i ≡ n [MOD Q*r] := by
  have hstep (i : ℕ) (hi : i≤r) : f i ≡ f 0+Q*i [MOD Q*r] := by
    induction i with
    | zero => rw [mul_zero,add_zero]
    | succ i ih =>
      apply (hf i hi).trans
      rw [Nat.mul_succ,←add_assoc]
      exact (ih (by omega)).add_right _
  obtain ⟨v,hv⟩ := mod_compl (Nat.mul_pos hh hr) (f 0) n
  have he' : v ≡ 0 [MOD Q] := by
    apply ModEq.add_left_cancel' (f 0)
    rw [add_zero]
    exact (hv.of_dvd (Nat.dvd_mul_right _ _)).trans he.symm
  obtain ⟨u,rfl⟩ := modEq_zero_iff_dvd.mp he'
  have hu := Nat.mod_lt u hr
  exact ⟨u%r,hu,(hstep _ hu.le).trans ((((mod_modEq u r).mul_left' Q).add_left _).trans hv)⟩

theorem tab_covers {r : ℕ} (hr : 3≤r) (n : ℕ) (hn : n ≡ r-1 [MOD r]) :
    ∃ i j, i<r ∧ j<r ∧ tab r i j ≡ n [MOD r^3] := by
  have h0 : 0<r := by omega
  have h : tab r 0 0 ≡ n [MOD r] := by
    have ht := (lo2 hr (Nat.zero_le r)).mul (hi2 hr (Nat.zero_le r))
    rw [mul_one] at ht
    exact ht.trans hn.symm
  obtain ⟨i,hi,he⟩ := fill h0 h0 (fun i => tab r i 0) (fun _ hu => first_step hr hu) n h
  rw [←pow_two] at he
  obtain ⟨j,hj,he'⟩ := fill h0 (Nat.pow_pos h0 : 0<r^2) (tab r i)
    (fun _ hu => second_step hr hi.le hu) n he
  exact ⟨i,j,hi,hj,by rw [_root_.pow_succ r 2];exact he'⟩

theorem explicit_dictionary {r : ℕ} (hr : 3≤r) (n : ℕ) :
    ∃ i j, i<r ∧ j<r ∧ LargeHits r (tab r i j) n := by
  have h0 : 0<r := by omega
  have h2 : 0<r^2 := Nat.pow_pos h0
  have hd : r ∣ r^3 := dvd_pow_self r (by decide)
  obtain ⟨a,ha,ha',he⟩ := small_rep h2 (n/r)
  let v := r*a-1
  have h1 : 1<v := by have := Nat.le_mul_of_pos_right r ha;dsimp [v]; omega
  have h2' : v+1=r*a := by dsimp [v] at *; omega
  have eh : v ≡ r-1 [MOD r] := by
    apply ModEq.add_right_cancel' 1
    rw [h2']
    exact (modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)).trans (shift1 hr).symm
  obtain ⟨i,j,hi,hj,eb⟩ := tab_covers hr v eh
  let b := tab r i j
  have hg : b.Coprime r := by
    have he' : b+1 ≡ 0 [MOD r] :=
      (((eb.of_dvd hd).trans eh).add_right 1).trans (shift1 hr)
    have hp := modEq_zero_iff_dvd.mp he'
    refine coprime_of_dvd fun p pp pd hpr => ?_
    exact pp.not_dvd_one ((Nat.dvd_add_iff_right pd).mpr (dvd_trans hpr hp))
  obtain ⟨z,hz⟩ := solve_linear (hg.pow_right 3) 1
  have hz' : b^(r+1)*z^r ≡ b [MOD r^3] := by
    rw [_root_.pow_succ' b r,mul_assoc,←mul_pow]
    simpa only [one_pow,mul_one] using (hz.pow r).mul_left b
  have hh : b+1 ≡ r*(n/r) [MOD r^3] := by
    apply (eb.add_right 1).trans
    rw [h2',show r^3=r*r^2 by ring]
    exact he.mul_left' r
  have hmod := Nat.mod_lt n h0
  obtain ⟨x,hx⟩ := select_ones h0 (r-1) (n%r) (by omega)
  refine ⟨i,j,hi,hj,enlarge hr (hits_from_cubic hr (tab_good hr i j) ⟨x,z,?_⟩)⟩
  change 1+body r b x z ≡ n [MOD r^3]
  unfold body
  rw [hx,show 1+(n%r + b^(r+1)*z^r) = n%r+(b^(r+1)*z^r+1) by omega]
  simpa only [Nat.mod_add_div] using ((hz'.add_right 1).trans hh).add_left (n%r)

#print axioms tab_good
#print axioms tab_covers
#print axioms explicit_dictionary
end Erdos1107.Template
