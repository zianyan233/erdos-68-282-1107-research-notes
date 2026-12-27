import QuadProduct
import DiffLayers

namespace E68.Quad
open E68.Differences E68.Hyper
noncomputable section
set_option maxHeartbeats 780000

def c (i : ℕ) : ℝ := ((i.factorial:ℝ)-1) * resid i 0
def J (i : ℕ) : ℝ := r 1 i - c i
def g (l i : ℕ) : ℝ := 1 / (((i+l).factorial:ℝ)-1)
def leader (l i : ℕ) : ℝ := f (i+l) - reduced l l i
def part (l i : ℕ) : ℝ := leader l i + leader l i * g l i

theorem subΔ (h : ℕ) (u v : ℕ → ℝ) (i : ℕ) :
    Δ h (fun j => u j - v j) i = Δ h u i - Δ h v i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [Δsucc, ih]; ring

theorem J_sub (i h : ℕ) : Δ h J i = Δ h (r 1) i - Δ h c i := subΔ _ _ _ _

theorem g_sum {i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (h : ℕ) :
    HasSum (fun k : ℕ => Δ h (fun j => f (j+l) ^ (k+1)) i) (Δ h (g l) i) := by
  induction h generalizing i with
  | zero =>
    have hs := row (i+l-2)
    simp only [base,show i+l-2+2=i+l by omega] at hs
    simp only [Δ, f, g, div_pow, one_pow]
    exact hs
  | succ h ih => exact (ih hi).sub (ih (show 1 ≤ i+1 by omega))

theorem f_cone {i l h : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hh : 4*h ≤ (i+1)*(i+1)) : Cone (fun j => f (j+l)) i h := by
  intro j hj p hp
  rw [shift]
  exact (F_bound (by omega : 1 ≤ j+l)
    ((show 4*p ≤ (i+1)*(i+1) by omega).trans
      (Nat.mul_le_mul (by omega) (by omega)))).1.le

theorem g_cone {i l h : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hh : 4*h ≤ (i+1)*(i+1)) : Cone (g l) i h := by
  have hc := f_cone hi hl hh
  intro j hj p hp
  rw [← (g_sum (by omega : 1 ≤ j) hl p).tsum_eq]
  exact tsum_nonneg (fun k => cone_pow hc (k+1) j hj p hp)

theorem leader_eq (i l h : ℕ) :
    Δ h (leader l) i = F (i+l) h - Δ h (reduced l l) i := by
  unfold leader
  rw [subΔ,shift]
  rfl

theorem leader_cone {i l h : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hh : 4*h ≤ (i+1)*(i+1)) : Cone (leader l) i h := by
  intro j hj p hp
  rw [leader_eq]
  exact sub_nonneg.mpr ((reduced_fits hl l) j p (by omega)
    ((show 4*p ≤ (i+1)*(i+1) by omega).trans
      (Nat.mul_le_mul (by omega) (by omega)))).2

theorem prod_cone {i l h : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hh : 4*h ≤ (i+1)*(i+1)) : Cone (fun j => leader l j * g l j) i h := by
  have hc := leader_cone hi hl hh
  have hg := g_cone hi hl hh
  intro j hj p hp
  exact cone_mul (fun x hx q hq => hc x (by omega) q (by omega))
    (fun x hx q hq => hg x (by omega) q (by omega))

theorem cone_le {i h : ℕ} {u : ℕ → ℝ} (hc : Cone u i h) :
    Δ h u i ≤ u i := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Δsucc]
    exact le_trans (sub_le_self _ (hc (i+1) (by omega) h (by omega)))
       (ih (fun x hx q hq => hc x hx q (by omega)))

theorem part_bounds {i l h : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hh : 4*h ≤ (i+1)*(i+1)) :
    0 ≤ Δ h (part l) i ∧
    ((i:ℝ)-1)*F (i+l) h ≤ ((i:ℝ)+1)*Δ h (part l) i ∧
    Δ h (part l) i ≤ F (i+l) h + 2*f (i+l)^2 := by
  have hc := prod_cone hi hl hh
  have hp := hc i le_rfl h le_rfl
  have hb := leader_cone hi hl hh i le_rfl h le_rfl
  unfold part
  rw [linear]
  refine ⟨add_nonneg hb hp,?_,?_⟩
  · rw [leader_eq]
    nlinarith only [mul_nonneg (show 0 ≤ (i:ℝ)+1 by positivity) hp, reduced_bound hl hi hh]
  · have hu := cone_le hc
    have hg : g l i ≤ 2*f (i+l) := by
      have h2 : (2:ℝ) ≤ ((i+l).factorial:ℝ) := by
        exact_mod_cast (le_trans (by omega : 2 ≤ i+l) (Nat.self_le_factorial _))
      unfold g f
      have hd : 0 < ((i+l).factorial:ℝ)-1 := by linarith
      field_simp
      linarith
    have hl' : leader l i ≤ f (i+l) := sub_le_self _ ((reduced_fits hl l) i 0 hi (by omega)).1
    have hl2 : 0 ≤ g l i := g_cone hi hl hh i le_rfl 0 (by omega)
    have hn := hu.trans (mul_le_mul hl' hg hl2 (by unfold f; positivity))
    rw [leader_eq]
    nlinarith only [hn, ((reduced_fits hl l) i h hi hh).1]

theorem J_sum {i : ℕ} (hi : 1 ≤ i) (h : ℕ) :
    HasSum (fun t : ℕ => Δ h (part (t+1)) i) (Δ h J i) := by
  induction h generalizing i with
  | zero =>
    have hs := (sum_piece (by decide : 1 ≤ 1) i).hasSum.sub
      ((shifted hi).hasSum.mul_left ((i.factorial:ℝ)-1))
    simp only [Δ, J, r, c, res_init]
    apply hs.congr_fun
    intro t
    have h2 : (2:ℝ) ≤ ((i+(t+1)).factorial:ℝ) := by
      exact_mod_cast (le_trans (by omega : 2 ≤ i+(t+1)) (Nat.self_le_factorial _))
    have hd : 0 < ((i+(t+1)).factorial:ℝ)-1 := by linarith
    unfold part leader g reduced piece f
    rw [pow_one]
    field_simp
    ring
  | succ h ih => exact (ih hi).sub (ih (show 1 ≤ i+1 by omega))

theorem J_lower {i h : ℕ} (hi : 1 ≤ i) (hh : 4*h ≤ (i+1)*(i+1)) :
    ((i:ℝ)-1)*F (i+1) h ≤ ((i:ℝ)+1)*Δ h J i := by
  have hs := J_sum hi h
  have hl := part_bounds hi (show 1 ≤ 0+1 by omega) hh
  rw [← hs.tsum_eq]
  refine hl.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact hs.summable.le_tsum 0 (fun t _ => (part_bounds hi (Nat.succ_pos t) hh).1)

end
#print axioms part_bounds
#print axioms J_lower
end E68.Quad
