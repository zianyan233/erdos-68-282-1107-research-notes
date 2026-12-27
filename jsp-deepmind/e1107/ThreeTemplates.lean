import Dictionary
import Dyadic
/-! 对 2 的幂次，允许每个 n 在多个“只有一扭曲”的型中挑选时，
    最少模板数恰为 3。 -/
namespace Erdos1107.Template
open Nat

def seed (r : ℕ) := (r-1)*(2*r-1)

lemma seed_good {r : ℕ} (hr : 4≤r) : Good r (seed r) := by
  have hr' : 3≤r := by omega
  exact (Good.mul (by simpa using three_good hr' (j:=1) (by decide) (by decide)
    : Good r (r-1)) (three_good hr' (j:=2) (by decide) (by decide)))

lemma seed_class {r : ℕ} (h : 4∣r) (hr : 4≤r) :
    seed r ≡ 1+r [MOD 4*r] := by
  apply ModEq.symm
  obtain ⟨u,rfl⟩ := h
  cases u with
  | zero => omega
  | succ v =>
    have he : seed (4*(v+1)) = 1+4*(v+1)+4*(4*(v+1))*(2*v+1) := by
      unfold seed
      rw [show 4*(v+1)-1=4*v+3 by omega,show 2*(4*(v+1))-1=8*v+7 by omega]
      ring
    rw [he]
    exact Nat.modEq_add_modulus_mul_iff.mpr ModEq.rfl

lemma seed_pow {r : ℕ} (h : 4∣r) (hr : 4≤r) (j : ℕ) :
    (seed r)^j ≡ 1+j*r [MOD 4*r] := by
  induction j with
  | zero => rw [zero_mul,add_zero,pow_zero]
  | succ j ih =>
    rw [_root_.pow_succ]
    apply (ih.mul (seed_class h hr)).trans
    obtain ⟨u,hu⟩ := h
    have he : (1+j*r)*(1+r) = 1+(j+1)*r+4*r*(j*u) := by rw [hu];ring
    rw [he]
    exact Nat.add_modulus_mul_modEq_iff.mpr ModEq.rfl

lemma expand_j (k j : ℕ) :
    let r := 2^(k+2)
    let c := ((seed r)^j)^(r+1)
    c ≡ 1+j*r [MOD 4*r] ∧ c ≡ 1 [MOD 2] := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  have h4 : 4∣r := pow_dvd_pow 2 (show 2≤k+2 by omega)
  have h2 : 2∣r := (by decide : 2∣4).trans h4
  have hb := seed_pow h4 hr j
  have he : (seed r)^j ≡ 1 [MOD 2] := by
    apply (hb.of_dvd (dvd_mul_of_dvd_right h2 _)).trans
    have hz : j*r ≡ 0 [MOD 2] := modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h2 _)
    simpa only [add_zero] using hz.add_left 1
  refine ⟨?_,by simpa only [one_pow] using he.pow (r+1)⟩
  have hx := binary_res k ((seed r)^j)
  change (seed r)^j%2=1 at he
  rw [he] at hx
  change ((seed r)^j)^(r+1) ≡ 1+j*r [MOD 4*r]
  rw [_root_.pow_succ _ r]
  simpa only [one_mul] using hx.mul hb

lemma choose_j {r N : ℕ} (hN : N≤4*r) :
    ∃ j, 1≤j ∧ j≤3 ∧ (N≤r ∨ (1+j*r≤N ∧ N≤j*r+r)) := by
  by_cases h : N≤2*r
  · exact ⟨1,by decide,by decide,by omega⟩
  by_cases h' : N≤3*r
  · exact ⟨2,by decide,by decide,by omega⟩
  exact ⟨3,by decide,by decide,by omega⟩

lemma choose_dyadic (k n : ℕ) :
    let r := 2^(k+2)
    ∃ j, 1≤j ∧ j≤3 ∧ ∀ a, Hits r ((seed r)^j) n (2^a) := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  have h0 : 0<r := by omega
  obtain ⟨N,h1,hN,he⟩ := small_rep (show 0<4*r by omega) n
  obtain ⟨j,hj,hj',h⟩ := choose_j hN
  let b := (seed r)^j
  refine ⟨j,hj,hj',fun a => ?_⟩
  change Hits r b n (2^a)
  rcases h with h|⟨hl,hh⟩
  · obtain ⟨x,hx⟩ := select_ones h0 (r-1) (N-1) (by omega)
    have hh : N-1+1 ≡ n [MOD 4*r] := by rwa [Nat.sub_add_cancel h1]
    obtain ⟨y,_,hy⟩ := lift_jump (k+2) (N-1) 1 n a ModEq.rfl hh
    refine ⟨y,x,0,?_⟩
    unfold body
    rw [hx,zero_pow h0.ne',mul_zero,add_zero,add_comm]
    rw [one_mul] at hy
    exact hy.of_dvd (Nat.dvd_mul_left _ _)
  · obtain ⟨x,hx⟩ := select_ones h0 (r-1) (N-(1+j*r)) (by omega)
    obtain ⟨hc,hc'⟩ := expand_j k j
    have hbase : (N-(1+j*r))+b^(r+1) ≡ n [MOD 4*r] := by
      apply (hc.add_left _).trans
      rw [Nat.sub_add_cancel hl]
      exact he
    obtain ⟨z,_,hz⟩ := lift_jump (k+2) _ _ n a hc' hbase
    refine ⟨0,x,z,?_⟩
    unfold body
    rw [zero_pow h0.ne',zero_add,hx]
    exact hz.of_dvd (Nat.dvd_mul_left _ _)

theorem three_templates (k n : ℕ) :
    let r := 2^(k+2)
    ∃ j, 1≤j ∧ j≤3 ∧ LargeHits r ((seed r)^j) n := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  have h3 : 3≤r := by omega
  obtain ⟨j,hj,hj',h⟩ := choose_dyadic k n
  refine ⟨j,hj,hj',enlarge h3 (hits_from_powers ?_)⟩
  intro p pp a
  by_cases hd : p ∣ r
  · have he : p=2 := (prime_dvd_prime_iff_eq pp prime_two).mp (pp.dvd_of_dvd_pow hd)
    subst p; exact h a
  · exact hits_good h3 ((seed_good hr).pow _) pp hd n a

lemma interval_weak {r n u t : ℕ} (hn : r < n) (hm : n < 4*r)
    (hu : u < 4*r) (ht : t ≤ r) (e : t+u ≡ n [MOD 4*r]) :
    u ≤ n ∧ n ≤ u+r := by
  change (t+u)%(4*r)=n%(4*r) at e
  rw [Nat.mod_eq_of_lt hm] at e
  by_cases h : t+u < 4*r
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 4*r ≤ t+u),Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem two_templates_fail (k A B : ℕ) :
    let r := 2^(k+2)
    ∃ n, r<n ∧ n<4*r ∧
     ∀ xs : List ℕ, xs.length ≤ r → ∀ z c : ℕ, (c=A ∨ c=B) →
       ¬ ((xs.map (fun x => x^r)).sum+c*z^r ≡ n [MOD 4*r]) := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  have hg : ∃ n : ℕ, r<n ∧ n<4*r ∧
      ¬ ((A%(4*r)≤n ∧ n≤A%(4*r)+r) ∨ (B%(4*r)≤n ∧ n≤B%(4*r)+r)) := by
    by_contra h
    push Not at h
    have h1 := h (r+1) (by omega) (by omega)
    have h2 := h (2*r+2) (by omega) (by omega)
    have h3 := h (3*r+3) (by omega) (by omega)
    omega
  obtain ⟨n,hn,hm,hgap⟩ := hg
  refine ⟨n,hn,hm,?_⟩
  intro xs hxs z c hc he
  obtain ⟨t,ht,et⟩ := pure_sum_binary (k:=k) xs
  have ht' : t ≤ r := ht.trans hxs
  have e : t+c%(4*r)*(z%2) ≡ n [MOD 4*r] :=
    (et.add ((mod_modEq c (4*r)).symm.mul (binary_res k z))).symm.trans he
  rcases Nat.mod_two_eq_zero_or_one z with hz|hz
  · rw [hz,mul_zero,add_zero] at e
    have := e.eq_of_lt_of_lt (by omega) hm
    omega
  rw [hz,mul_one] at e
  have h := interval_weak hn hm (Nat.mod_lt _ (by omega)) ht' e
  rcases hc with rfl|rfl
  · exact hgap (Or.inl h)
  · exact hgap (Or.inr h)

#print axioms three_templates
#print axioms two_templates_fail
end Erdos1107.Template
