import ArcCells
namespace E68.Arc
open Finset E68.Crown
noncomputable section
set_option maxHeartbeats 1600000

def rate : ℕ → ℕ → ℕ
  | d, 0 => d
  | d, k+1 => rate (8*d*d) k

theorem above (d k : ℕ) : d ≤ rate d k := by
  induction k generalizing d with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rate]
    apply le_trans _ (ih (8*d*d))
    obtain rfl | h := Nat.eq_zero_or_pos d
    · simp
    · nlinarith

theorem iter {P H k d : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} {e : ℝ}
    (hd : 0 < d) (hH : 4*rate d k ≤ H) (hp : H ≤ P)
    (hs : s ⊆ range P) (hn : ∀ x ∈ s, Near (f x) e)
    (hk : ∀ (u : Finset ℕ), u ⊆ range P → ∀ l : List ℕ, l.length = k → short l H →
      (∀ x ∈ u, Near (step l f x) (2^k*e)) → rate d k * u.card ≤ P) :
    d*s.card ≤ P := by
  induction k generalizing d s f e with
  | zero =>
    exact hk _ hs [] rfl (by unfold short;simp) (by simpa [step])
  | succ k ih =>
    have hm := above d (k+1)
    apply packed hd (by omega) hs
    intro g hg
    have hT : twins s g ⊆ range P := by exact (filter_subset _ _).trans hs
    apply ih (d:=8*d*d) (f:=dif (g+1) f) (e:=2*e) (by positivity)
      (by rw [rate] at hH;exact hH) hT
    · intro x hx
      obtain ⟨hx',hy⟩ := mem_filter.mp hx
      rw [dif,←Nat.add_assoc]
      exact dec (hn x hx') (hn _ hy)
    intro u hu l hl hL hV
    apply hk u hu ((g+1)::l) (by simp [hl])
    · intro a ha
      rcases List.mem_cons.mp ha with he|he
      · omega
      · exact hL a he
    rw [step,shift,show (2:ℝ)^(k+1)*e=2^k*(2*e) by ring]
    exact hV

#print axioms above
#print axioms iter
end
end E68.Arc
