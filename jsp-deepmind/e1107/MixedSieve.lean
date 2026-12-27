import FifthWindow

/-! BE：小代表与附加模数 Q 互素，无须规定 Q 的素因子大小。 -/
namespace Erdos1107.Flex.Mixed
open Finset Nat Small Template
open scoped Classical
theorem sieve_mod (s : Finset ℕ) (a : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5≤p)
    {B : ℕ} (hb : 0<B) (sc : ∀ p ∈ s, B.Coprime p) :
    ∃ j : ℕ, j < B*(6^s.card+1) ∧ j ≡ a [MOD B] ∧
      ∀ p ∈ s, ¬p ∣ 3*j+1 ∧ ¬p ∣ 3*j+2 := by
  let N := B*(6^s.card+1)
  have he := (abs_le.mp (error_bound s N hs B a hb sc)).1
  have hc : (box s N B a).Nonempty := by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    rw [e,card_empty,Nat.cast_zero,zero_sub] at he
    have he' := mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp he)
      (show (0:ℚ) ≤ 2^s.card by positivity)
    have hr := rate_lb s (fun z hz => (hs z hz).2)
    have hh : (N:ℚ)/B ≤ (6:ℚ)^s.card := by
      calc
        _ ≤ (N:ℚ)/B*(2^s.card*rate s) := le_mul_of_one_le_right (by positivity) hr
        _ = 2^s.card*((N:ℚ)/B*rate s) := by ring
        _ ≤ 2^s.card*3^s.card := he'
        _ = (6:ℚ)^s.card := by rw [← mul_pow]; norm_num
    dsimp [N] at hh
    have hp : 0<(B:ℚ) := by exact_mod_cast hb
    push_cast at hh
    rw [mul_div_cancel_left₀ _ hp.ne'] at hh
    linarith
  obtain ⟨j,hj⟩ := hc
  obtain ⟨hj,hja,hjg⟩ := mem_filter.mp hj
  exact ⟨j,mem_range.mp hj,hja,hjg⟩

lemma strip (C : ℕ) (hc : 0<C) :
    ∃ k a d : ℕ, 0<k ∧ k≤C ∧ (d=1 ∨ d=2) ∧ C=k*(3*a+d) ∧
      ∀ p : ℕ, p.Prime → 5≤p → ¬p∣k := by
  induction C using Nat.strong_induction_on with
  | ind C ih =>
    by_cases h3 : 3 ∣ C
    · obtain ⟨t,ht⟩ := h3
      obtain ⟨k,a,d,hk,hk',hd,he,hu⟩ := ih t (by omega) (by omega)
      refine ⟨3*k,a,d,by omega,by omega,hd,by rw [mul_assoc,← he];exact ht,?_⟩
      intro p hp h5 he'
      rcases hp.dvd_mul.mp he' with h|h
      · have := Nat.le_of_dvd (by decide : 0<3) h
        omega
      · exact hu p hp h5 h
    · refine ⟨1,C/3,C%3,by decide,hc,by omega,by rw [one_mul,div_add_mod],?_⟩
      exact fun _ hp _ => hp.not_dvd_one

def inert (Q : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ Q → p%3=2
def cost (B Q : ℕ) := 6*B^2*6^Q.primeFactors.card

theorem representative {B Q U : ℕ} (hb : 0<B) (h2 : 2∣B)
    (hq : 0<Q) (h3 : 3∣B) (hu : U.Coprime Q) :
    ∃ A : ℕ, 0<A ∧ A≤cost B Q ∧ A ≡ U [MOD B] ∧ A.Coprime Q := by
  obtain ⟨C,hc,hb',he⟩ := small_rep hb U
  obtain ⟨k,a,d,hk,hk',hd,he',hu'⟩ := strip C hc
  let s := Q.primeFactors.filter fun p => ¬p∣B
  have hs (p) (hp : p ∈ s) : p.Prime ∧ 5≤p := by
    obtain ⟨hp',hn⟩ := mem_filter.mp hp
    obtain ⟨pp,_,_⟩ := mem_primeFactors.mp hp'
    have hne3 : p≠3 := by rintro rfl; contradiction
    have hne4 : p≠4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pp
    have := pp.two_le
    have hne : p≠2 := by rintro rfl; contradiction
    exact ⟨pp,by omega⟩
  have sc : ∀ p ∈ s, B.Coprime p := fun p hp =>
    ((hs p hp).1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm
  obtain ⟨j,hj,hja,hjg⟩ := sieve_mod s a hs hb sc
  have hA : k*(3*j+d) ≡ U [MOD B] := by
    apply ModEq.trans _ he
    rw [he']
    exact (((hja.mul_left 3).add_right d).mul_left k)
  refine ⟨k*(3*j+d),Nat.mul_pos hk (by omega),?_,hA,?_⟩
  · have h1 : 0<6^s.card := Nat.pow_pos (by decide)
    have h2' : B*(6^s.card+1) ≤ 2*(B*6^s.card) := by
      rw [mul_add,mul_one]
      have := Nat.le_mul_of_pos_right B h1
      omega
    calc
      _ ≤ B*(6*(B*6^s.card)) := Nat.mul_le_mul (hk'.trans hb') (by omega)
      _ = 6*B^2*6^s.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (card_le_card (filter_subset _ _)))
  · apply Nat.coprime_of_dvd
    intro p hp pA pq
    by_cases hB : p∣B
    · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((hA.dvd_iff hB).mp pA) pq hu
    · have ps : p ∈ s := mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hp,pq,hq.ne'⟩,hB⟩
      have h := (hp.dvd_mul.mp pA).resolve_left (hu' _ hp (hs _ ps).2)
      rcases hd with rfl|rfl
      · exact (hjg _ ps).1 h
      · exact (hjg _ ps).2 h
#print axioms sieve_mod
#print axioms strip
#print axioms representative
end Erdos1107.Flex.Mixed
