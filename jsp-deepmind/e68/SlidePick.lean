import SlideBox
import SlideRank
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1650000
variable {K n r L H : ℕ} {u : ℕ → ℕ}

def alphabet (K n L : ℕ) : ℕ := Nat.lcmUpto (n+L) * (K^n*(2*K)^L)
def room (K n r L H : ℕ) :=
  (dim K*(r+1) * (H*alphabet K n L)+1)^L < (H+1)^(dim K*(r+1))

theorem data (hu : Fits u K n) (hp : 0 < K) (t : Fin L) (x : Slot K r) :
    ∃ g : ℕ, g ≤ alphabet K n L ∧ (Nat.lcmUpto (n+L):ℚ)*weight u t.val x = g := by
  obtain ⟨z,hz⟩ := eg_clear hu hp x.1 (by omega : t.val-x.2.val ≤ L)
  have he : (Nat.lcmUpto (n+L):ℚ)*weight u t.val x = ((t.val.choose x.2.val)*z:ℕ) := by
    rw [weight,mul_left_comm, hz,Nat.cast_mul]
  refine ⟨_,?_,he⟩
  rw [←Nat.cast_le (α:=ℚ),←he,alphabet]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (weight_bounds hu hp t.val x).2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (Nat.pow_le_pow_right (by omega : 0<2*K) t.isLt.le)

theorem make (hu : Fits u K n) (hp : 0 < K) (hb : room K n r L H) :
    ∃ c : Slot K r → ℤ, c ≠ 0 ∧ (∀ x, |c x| ≤ H) ∧ quiet (jet (cutG u) (build c)) L := by
  obtain ⟨c,hc,hm,hz⟩ := short (L:=L) (H:=H) (A:=alphabet K n L)
    (fun t (x : Slot K r) => weight u t.val x)
    (Nat.lcmUpto_pos _) (data hu hp) (by
      rw [Fintype.card_prod,Fintype.card_fin]
      exact hb)
  refine ⟨c,hc,hm,?_⟩
  intro t ht
  have hw : PowerSeries.coeff t (jet (cutG u) (build c)) = 0 := by
    apply (mul_eq_zero.mp ((build_coeff u c t).trans (hz ⟨t,ht⟩))).resolve_left
    exact_mod_cast Nat.factorial_ne_zero _
  exact hw

theorem many (hu : Fits u K n) (hp : 0 < K) (hb : room K n r L H)
    (hl : cost r (dim K - 1) < L) :
    ∃ c : Slot K r → ℤ, (∀ x, |c x| ≤ H) ∧ quiet (jet (cutG u) (build c)) L ∧
      ∀ v : Key K → ℚ, v ≠ 0 →
        ∃ m < dim K + (cost r (dim K) - L), test v (tower (sys u K) (build c) m) ≠ 0 := by
  obtain ⟨c,hc,hm,hz⟩ := make hu hp hb
  exact ⟨c,hm,hz,fun _ hv => rank hu (built c) (build_ne hc) hz hl hv⟩

#print axioms make
#print axioms many
end
end E68.Slide
