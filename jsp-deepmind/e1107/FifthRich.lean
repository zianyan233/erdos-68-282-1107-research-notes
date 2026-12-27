import FifthSmooth

/-! AI：从大除数和小根基自动送入任意五次幂窗。 -/
namespace Erdos1107.Flex
open Nat Filter Finset

def radical (g : ℕ) := ∏ p ∈ g.primeFactors,p

lemma radical_pos {g : ℕ} (hg : 0<g) : 0<radical g :=
  Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) hg

lemma prime_radical {g p : ℕ} (hg : 0<g) (hp : p.Prime) (hd : p∣g) : p∣radical g :=
  dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hp,hd,hg.ne'⟩)

lemma fifth_extract {g : ℕ} (hg : 0<g) :
    ∃ G z : ℕ, g=G^5*z ∧ z ∣ radical g ^ 4 := by
  let P (x : ℕ) := x^5 ∣ g
  let _ : DecidablePred P := fun x => by dsimp [P];infer_instance
  let G := Nat.findGreatest P g
  have h0 : P 1 := by simp [P]
  have h : G^5 ∣ g := Nat.findGreatest_spec (show 1≤g from hg) h0
  obtain ⟨z,he⟩ := h
  have hz : 0<z := Nat.pos_of_mul_pos_left (he ▸ hg : 0<G^5*z)
  have hgp : 0<G := Nat.pos_of_dvd_of_pos (dvd_trans
    (dvd_pow (dvd_refl G) (by decide : 5≠0)) (show G^5∣g from ⟨z,he⟩)) hg
  have hsub : z.primeFactors ⊆ g.primeFactors := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := mem_primeFactors.mp hp
    exact mem_primeFactors.mpr ⟨h1,by rw [he];exact dvd_mul_of_dvd_right h2 _,hg.ne'⟩
  refine ⟨G,z,he,?_⟩
  have hsmall : ∀ p∈z.primeFactors, z.factorization p ≤ 4 := by
    intro p hp
    have hpr := (mem_primeFactors.mp hp).1
    by_contra! hh
    have hd : (G*p)^5 ∣ g := by
      rw [he,mul_pow]
      exact Nat.mul_dvd_mul (dvd_refl _) ((hpr.pow_dvd_iff_le_factorization hz.ne').mpr hh)
    have ht : G*p≤G := Nat.le_findGreatest
      (Nat.le_of_dvd hg (dvd_trans (dvd_pow (dvd_refl _) (by decide : 5≠0)) hd)) (show P (G*p) from hd)
    exact hpr.one_lt.not_ge (Nat.le_of_mul_le_mul_left (ht.trans (by rw [mul_one])) hgp)
  apply dvd_trans _ (pow_dvd_pow_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ (fun p=>p) hsub) 4)
  rw [← Finset.prod_pow]
  calc
    _ = ∏ p ∈ z.primeFactors, p^z.factorization p :=
      Nat.prod_primeFactors_pow_factorization hz.ne'
    _ ∣ _ := by
      refine ⟨∏ p ∈ z.primeFactors, p^(4-z.factorization p),?_⟩
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [←pow_add,Nat.add_sub_of_le (hsmall p hp)]

theorem rich_fifth {n q g : ℕ} (hq : 8≤q) (hn : 0<n) (ht : threshold (2*q) ≤ n)
    (hd : g∣n) (hl : n^(3*q+1) ≤ g^(4*q)) (hs : (radical g)^(40*q) ≤ n) :
    PositiveFour n := by
  have hg := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨G,z,he,hz⟩ := fifth_extract hg
  have hG : G^5 ∣ g := ⟨z,he⟩
  apply smooth_fifth hq hn ht (hG.trans hd)
  · have hz' := Nat.le_of_dvd (Nat.pow_pos (radical_pos hg)) hz
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = (n^(3*q+1))^2 := by rw [←_root_.pow_succ,←pow_mul,show 6*q+1+1=(3*q+1)*2 by ring]
      _ ≤ (g^(4*q))^2 := Nat.pow_le_pow_left hl _
      _ = G^(40*q)*z^(8*q) := by rw [he,← pow_mul,mul_pow,← pow_mul];ring
      _ ≤ G^(40*q)*((radical g)^4)^(8*q) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz' _)
      _ ≤ G^(40*q)*n := by
        apply Nat.mul_le_mul_left
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (radical_pos hg) (by omega : 4*(8*q) ≤ 40*q)).trans hs
  · intro p hp hpG
    have hpg := dvd_trans (dvd_pow hpG (by decide : 5≠0)) hG
    have hpr := Nat.le_of_dvd (radical_pos hg) (prime_radical hg hp hpg)
    exact (Nat.pow_le_pow_left hpr _).trans hs

theorem rich_eventually (q : ℕ) (hq : 8≤q) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, g ∣ n → n^(3*q+1)≤g^(4*q) →
      (radical g)^(40*q)≤n → SumOfRPowerful 3 n := by
  filter_upwards [eventually_ge_atTop (threshold (2*q)),eventually_ge_atTop 1] with n ht hn
  exact fun _ hd hl hs => positive_goal (rich_fifth hq hn ht hd hl hs)

theorem high_power (q : ℕ) (hq : 8≤q) :
    ∀ᶠ n : ℕ in atTop, ∀ a k : ℕ, a^k ∣ n → n^(3*q+1)≤(a^k)^(4*q) →
      a^(40*q)≤n → SumOfRPowerful 3 n := by
  filter_upwards [rich_eventually q hq,eventually_ge_atTop 1] with n ht hn
  intro a k hd hl hs
  apply ht _ hd hl
  by_cases h : k=0
  · simpa [h,radical] using hn
  · have ha := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_pow (dvd_refl a) h) hd) hn
    unfold radical
    rw [Nat.primeFactors_pow _ h]
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)) _).trans hs

#print axioms fifth_extract
#print axioms rich_fifth
#print axioms rich_eventually
#print axioms high_power

end Erdos1107.Flex
