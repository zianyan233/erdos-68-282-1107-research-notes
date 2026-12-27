import ContactPair

/-! Erdős #1107，r=3 的逐点子族，每一个固定正系数。 -/
namespace Erdos1107
open Nat Filter Contact Twist

theorem positive_sixth {m : ℕ} (hm : 0<m) :
    ∀ᶠ H in atTop, Flex.PositiveFour (m*H^6) := by
  obtain ⟨r,s,D,hr,hrs⟩ := ordered_pair hm
  obtain ⟨u2,um,k,hk0,hk1,hk,er,es⟩ := ratio hr hrs
  obtain ⟨hr,hs,hD,fr,fs,_⟩ := hr
  have hn : 0<D^2 := by positivity
  obtain ⟨w,hw,ha,hj⟩ := pivot hn u2
  obtain ⟨b,hb,hb'⟩ := find_b hn hk0 hk1 hk (B₀ w)
  obtain ⟨c,l,g,hc,uc,hp,hg,hu⟩ := reduce_ratios hk hb' ha hb.ap.ne' m um
  have pc : 0<C m k b :=
    div_pos (mul_pos_of_neg_of_neg (by simpa using hm) hk1) (sq_pos_of_ne_zero hb.ap.ne')
  obtain ⟨E,B,hE,uE,hB,hf,hC⟩ := cube_weight hc uc pc
  obtain ⟨N,F,G',sc⟩ := choose_scale hn hm hb (clean_scale hk hb' hp hg hE uE)
  filter_upwards [sc.last hn hw hp hg (hu hj)] with H ht
  obtain ⟨S,hS,hH,he,hw'⟩ := ht
  exact realize rfl hD hr hs fr fs hk hb' er es hb hE hB hf hC sc hS hH he hw'

theorem all_sixth (m : ℕ) : ∀ᶠ H in atTop, SumOfRPowerful 3 (m*H^6) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · filter_upwards with H
    exact ⟨[],by decide,by simp,by simp⟩
  exact (positive_sixth hm).mono (fun _ => Flex.positive_goal)

#print axioms positive_sixth
#print axioms all_sixth
end Erdos1107
