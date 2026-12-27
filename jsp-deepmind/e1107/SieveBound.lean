import SmallSieve
import Mathlib.Data.Nat.Factorization.Basic

/-! AI：小参数的有限筛上界。 -/
namespace Erdos1107.Small
open Finset Nat
open scoped Classical

def rate (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1-2/(p:ℚ))

lemma error_bound (s : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 5≤p) (q a : ℕ) (hq : 0<q)
    (hc : ∀ p ∈ s, q.Coprime p) :
    |((box s N q a).card:ℚ) - (N:ℚ)/q * rate s| ≤ (3:ℚ)^s.card := by
  induction s using Finset.induction_on generalizing q a with
  | empty =>
    simpa [box,rate] using one_class N a hq
  | @insert p s hp ih =>
    obtain ⟨hpp,hp5⟩ := hs p (mem_insert_self _ _)
    have sp : ∀ z ∈ s, z.Prime ∧ 5≤z := fun z hz => hs z (mem_insert_of_mem hz)
    have sc : ∀ z ∈ s, q.Coprime z := fun z hz => hc z (mem_insert_of_mem hz)
    have sq : ∀ z ∈ s, (q*p).Coprime z := by
      intro z hz
      refine (sc z hz).mul_left ((Nat.coprime_primes hpp (sp z hz).1).mpr ?_)
      rintro rfl
      contradiction
    obtain ⟨u,v,he⟩ := split_box hpp hp5 (hc p (mem_insert_self _ _)) s N a
    have h0 := abs_le.mp (ih sp q a hq sc)
    have h1 := abs_le.mp (ih sp (q*p) u (Nat.mul_pos hq hpp.pos) sq)
    have h2 := abs_le.mp (ih sp (q*p) v (Nat.mul_pos hq hpp.pos) sq)
    rw [he] at h0
    push_cast at h0 h1 h2
    have hmain : (N:ℚ)/q*rate (insert p s) =
       N/(q:ℚ)*rate s-2*((N:ℚ)/(q*p)*rate s) := by
      unfold rate
      rw [prod_insert hp]
      have hq' : (0:ℚ)<q := by exact_mod_cast hq
      have hp' : (0:ℚ)<p := by exact_mod_cast hpp.pos
      field_simp
    rw [hmain,card_insert_of_notMem hp,_root_.pow_succ,abs_le]
    constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

lemma rate_lb (s : Finset ℕ) (hs : ∀ p ∈ s, 5≤p) :
    1≤ (2:ℚ)^s.card*rate s := by
  unfold rate
  rw [← prod_const, ← prod_mul_distrib]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    refine one_le_mul_of_one_le_of_one_le ?_ (ih (fun z hz => hs z (mem_insert_of_mem hz)))
    have h : (5:ℚ) ≤ p := by exact_mod_cast hs p (mem_insert_self _ _)
    have hp' : (0:ℚ)<p := by linarith
    field_simp
    linarith

theorem sieve (s : Finset ℕ) (a : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5≤p) :
    ∃ j : ℕ, j ≤ 8*6^s.card ∧ j ≡ a [MOD 8] ∧
      ∀ p ∈ s, ¬p ∣ 3*j+1 ∧ ¬p ∣ 3*j+2 := by
  let N := 8*6^s.card + 1
  have sc : ∀ p ∈ s, (8:ℕ).Coprime p := by
    intro p hp
    obtain ⟨h,hp⟩ := hs p hp
    exact ((Nat.coprime_primes Nat.prime_two h).mpr (by omega)).pow_left 3
  have he := (abs_le.mp (error_bound s N hs 8 a (by decide) sc)).1
  have hc : (box s N 8 a).Nonempty := by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    rw [e,card_empty,Nat.cast_zero,zero_sub,Nat.cast_ofNat] at he
    have he' := mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp he)
      (show (0:ℚ) ≤ 2^s.card by positivity)
    have hr := rate_lb s (fun z hz => (hs z hz).2)
    have hh : (N:ℚ)/8 ≤ (6:ℚ)^s.card := by
      calc
      _ ≤ (N:ℚ)/8*(2^s.card*rate s) := le_mul_of_one_le_right (by positivity) hr
      _ = 2^s.card*((N:ℚ)/8*rate s) := by ring
      _ ≤ 2^s.card*3^s.card := he'
      _ = (6:ℚ)^s.card := by rw [← mul_pow]; norm_num
    dsimp [N] at hh
    push_cast at hh
    linarith
  obtain ⟨j,hj⟩ := hc
  obtain ⟨hj,hja,hjg⟩ := mem_filter.mp hj
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),hja,hjg⟩

#print axioms error_bound
#print axioms rate_lb
#print axioms sieve
end Erdos1107.Small
