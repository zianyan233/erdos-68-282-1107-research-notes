import FifthWindow

/-! AI：一组可截取的五次幂，根的素因子容许随 n 增长。 -/
namespace Erdos1107.Flex
open Nat Filter

lemma trim {n q G : ℕ} (hn : 0<n) (hg : 0<G) (hl : n^(6*q+1) ≤ G^(40*q))
    (hs : ∀ p, p.Prime → p ∣ G → p^(40*q)≤n) :
    ∃ H : ℕ, H ∣ G ∧ n^(6*q+1) ≤ H^(40*q) ∧ H^(40*q) ≤ n^(6*q+2) := by
  let P (x : ℕ) := x ∣ G ∧ x^(40*q) ≤ n^(6*q+2)
  let _ : DecidablePred P := fun x => by dsimp [P];infer_instance
  let H := Nat.findGreatest P G
  have h0 : P 1 := ⟨one_dvd _, by rw [one_pow]; exact Nat.pow_pos hn⟩
  have h : P H := Nat.findGreatest_spec (show 1≤G from hg) h0
  refine ⟨H,h.1,?_,h.2⟩
  by_contra! hh
  obtain ⟨m,he⟩ := h.1
  have hm : m≠1 := by
    intro h1
    have heq : G=H := by rw [he,h1,mul_one]
    exact hh.not_ge (heq ▸ hl)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm
  have hpg : p ∣ G := by rw [he];exact dvd_mul_of_dvd_right hpm _
  have hd : H*p ∣ G := he.symm ▸ Nat.mul_dvd_mul (dvd_refl _) hpm
  have hl' : P (H*p) := by
    refine ⟨hd,?_⟩
    rw [mul_pow,show 6*q+2=6*q+1+1 by rfl,_root_.pow_succ n]
    exact Nat.mul_le_mul hh.le (hs p hp hpg)
  have hu : H*p ≤ H := Nat.le_findGreatest (Nat.le_of_dvd hg hd) hl'
  exact hp.one_lt.not_ge (Nat.le_of_mul_le_mul_left
    (hu.trans (by rw [mul_one])) (Nat.pos_of_dvd_of_pos h.1 hg))

lemma exponent_top {q n H : ℕ} (hq : 8≤q) (hn : 0<n) (hh : H^(40*q) ≤ n^(6*q+2)) :
    H^(6*(2*q))*n ≤ n^(2*q) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
  rw [mul_pow, ←pow_mul, ←pow_mul n (2*q) 10,
    show 6*(2*q)*10=40*q*3 by ring,pow_mul H]
  calc
    _ ≤ (n^(6*q+2))^3*n^10 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
    _ = n^((6*q+2)*3+10) := by rw [←pow_mul n (6*q+2),←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hn (by omega)

theorem smooth_fifth {n q G : ℕ} (hq : 8≤q) (hn : 0<n) (ht : threshold (2*q)≤n)
    (hd : G^5 ∣ n) (hl : n^(6*q+1) ≤ G^(40*q))
    (hs : ∀ p, p.Prime → p ∣ G → p^(40*q)≤n) : PositiveFour n := by
  have hg : 0<G := Nat.pos_of_dvd_of_pos
    (dvd_trans (dvd_pow (dvd_refl G) (by decide : 5 ≠ 0)) hd) hn
  obtain ⟨H,hH,h1,h2⟩ := trim hn hg hl hs
  apply fifth_window (q:=2*q) (by omega) hn ht
    (dvd_trans (pow_dvd_pow_of_dvd hH 5) hd) _ (exponent_top hq hn h2)
  rw [show 3*(2*q)=6*q by ring,show 20*(2*q)=40*q by ring]
  exact h1

theorem smooth_eventually (q : ℕ) (hq : 8≤q) :
    ∀ᶠ n : ℕ in atTop, ∀ G, G^5 ∣ n → n^(6*q+1) ≤ G^(40*q) →
      (∀ p, p.Prime → p ∣ G → p^(40*q)≤n) → SumOfRPowerful 3 n := by
  filter_upwards [eventually_ge_atTop (threshold (2*q)),eventually_ge_atTop 1] with n ht hn
  exact fun _ hd hl hs => positive_goal (smooth_fifth hq hn ht hd hl hs)

#print axioms trim
#print axioms exponent_top
#print axioms smooth_fifth
#print axioms smooth_eventually
end Erdos1107.Flex
