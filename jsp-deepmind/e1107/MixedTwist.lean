import MixedWindow
/-! BE：把非惯性素数的要求化成有限三次剩余类的短区间覆盖。 -/
namespace Erdos1107.Flex.Mixed
open Nat Template

def short_classes (b Q L : ℕ) : Prop :=
  ∀ u : ℕ, u.Coprime Q → ∃ a : ℕ, 0<a ∧ a≤L ∧ a ≡ 1 [MOD b] ∧ a.Coprime Q ∧
    ∀ p : ℕ, p.Prime → p∣Q → (¬p∣b) → p%3=1 → ∃ v : ℕ, a*v^3 ≡ u [MOD p]

theorem fourth_compatible {A a p u U v : ℕ} (ha : a.Coprime p)
    (h : A*u ≡ U [MOD p]) (hv : a*v^3 ≡ u [MOD p]) :
    ∃ x : ℕ, A*a^4*x^3 ≡ U [MOD p] := by
  obtain ⟨x,hx⟩ := solve_linear ha v
  exact ⟨x,by
    rw [show A*a^4*x^3=A*(a*(a*x)^3) by ring]
    exact ((((hx.pow 3).mul_left a).trans hv).mul_left A).trans h⟩

theorem from_classes {b Q L : ℕ} (h3 : 3∣b) (h : short_classes b Q L) :
    twists b Q (L^4) := by
  intro A U ha hu
  obtain ⟨u,hU⟩ := solve_linear ha U
  have h0 : u.Coprime Q := by
    refine Nat.coprime_of_dvd fun p hp hd hq => ?_
    have e := (hU.dvd_iff hq).mp (dvd_mul_of_dvd_right hd A)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt e hq hu
  obtain ⟨a,hp,hl,hb,hq,hv⟩ := h u h0
  refine ⟨a^4,Nat.pow_pos hp,Nat.pow_le_pow_left hl _,
    full_of_le_full 3 _ (by decide : 3≤4) (full_pow _ 4),by simpa using hb.pow 4,?_⟩
  intro p pp pd pn
  by_cases hs : p%3=1
  · obtain ⟨v,hv⟩ := hv p pp pd pn hs
    exact fourth_compatible (hq.of_dvd_right pd) (hU.of_dvd pd) hv
  · have hne : ¬3∣p := by
      intro e
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp e
      exact pn (he ▸ h3)
    exact cube_new pp (by omega) ((ha.mul_left (hq.pow_left 4)).of_dvd_right pd) _

theorem split_window {n q K L : ℕ} (hq : 0<q) (hn : 0<n)
    (ht : threshold (4*q)≤n) (hK : 0<K) (hd : K^3∣n) (hx : 0<L)
    (hCl : ∀ b : ℕ, 0<b → b≤budget (n/n.gcd (K^5)) → 9∣b →
      short_classes b (K^5/n.gcd (K^5)) L)
    (hl : n^(3*q+1)*L^(8*q)≤(n.gcd (K^5))^(4*q))
    (hu : K^(6*q)*n≤n^q) : SumOfRPowerful 3 n := by
  apply positive_goal
  apply window_twists hq hn ht hK hd (Nat.pow_pos (n:=4) hx) _ _ hu
  · intro b hb hb' h9
    exact from_classes ((by decide : 3∣9).trans h9) (hCl b hb hb' h9)
  · rw [←pow_mul, show 4*(2*q)=8*q by omega]
    exact hl

#print axioms fourth_compatible
#print axioms from_classes
#print axioms split_window
end Erdos1107.Flex.Mixed
