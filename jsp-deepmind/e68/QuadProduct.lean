import QuadFactor

namespace E68.Quad
open E68.Differences
noncomputable section
set_option maxHeartbeats 850000

def Cone (u : ℕ → ℝ) (i h : ℕ) : Prop :=
  ∀ j ≥ i, ∀ p ≤ h, 0 ≤ Δ p u j

theorem cone_mul {u v : ℕ → ℝ} {i h : ℕ} (hu : Cone u i h) (hv : Cone v i h) :
    0 ≤ Δ h (fun j => u j * v j) i := by
  induction h generalizing u v i with
  | zero => exact mul_nonneg (hu i le_rfl 0 le_rfl) (hv i le_rfl 0 le_rfl)
  | succ h ih =>
    rw [← next]
    have he : (fun j => u j*v j - u (j+1)*v (j+1)) =
        (fun j => (u j - u (j+1))*v j + u (j+1)*(v j - v (j+1))) := by
      funext j; ring
    rw [he, linear]
    apply add_nonneg
    · apply ih
      · intro j hj p hp
        rw [next]
        exact hu j hj _ (by omega)
      · exact fun j hj p hp => hv j hj p (by omega)
    · apply ih
      · intro j hj p hp
        rw [shift]
        exact hu (j+1) (by omega) p (by omega)
      · intro j hj p hp
        rw [next]
        exact hv j hj _ (by omega)

theorem cone_pow {u : ℕ → ℝ} {i h : ℕ} (hu : Cone u i h) (k : ℕ) :
    Cone (fun j => u j ^ k) i h := by
  induction k with
  | zero =>
    simp only [pow_zero]
    intro j _ p _
    have e : ∀ p : ℕ, ∀ j, Δ p (fun _ => 1) j = if p=0 then 1 else 0 := by
      intro p
      induction p with
      | zero => simp [Δ]
      | succ p ih => intro j; rw [Δsucc, ih, ih]; simp
    rw [e]; split <;> norm_num
  | succ k ih =>
    simp only [pow_succ]
    intro j hj p hp
    apply cone_mul
    · exact fun l hl q hq => ih l (by omega) q (by omega)
    · exact fun l hl q hq => hu l (by omega) q (by omega)

def Fits (l : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ i h, 1 ≤ i → 4*h ≤ (i+1)*(i+1) → 0 ≤ Δ h u i ∧ Δ h u i ≤ F (i+l) h

theorem new_factor {l s : ℕ} (hl : 1 ≤ l) (hs : 1 ≤ s)
    {u v : ℕ → ℝ} (hu : Fits l u) (he : ∀ i : ℕ, ((i:ℝ)+s)*v i = u i)
    (i h : ℕ) (hi : 1 ≤ i) (hh : 4*h ≤ (i+1)*(i+1)) :
    0 ≤ Δ h v i ∧ ((i:ℝ)+1)*Δ h v i ≤ 2*F (i+l) h := by
  induction h generalizing i with
  | zero =>
    obtain ⟨ha,hb⟩ := hu i 0 hi hh
    change 0 ≤ u i at ha
    change u i ≤ F (i+l) 0 at hb
    change 0 ≤ v i ∧ ((i:ℝ)+1)*v i ≤ 2*F (i+l) 0
    rw [← he] at ha hb
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    have hc : 0 ≤ v i := nonneg_of_mul_nonneg_right ha (by positivity)
    exact ⟨hc,by nlinarith⟩
  | succ h ih =>
    have hinc : (i+1)*(i+1) ≤ (i+1+1)*(i+1+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨ha,hb⟩ := hu i (h+1) hi hh
    obtain ⟨hc,hd⟩ := ih (i+1) (by omega) ((show 4*h ≤ (i+1)*(i+1) by omega).trans hinc)
    have hp := scaled v i h (s:ℝ)
    rw [show (fun j : ℕ => ((j:ℝ)+s)*v j) = u from funext he] at hp
    have hv : 0 ≤ Δ (h+1) v i := by
      apply nonneg_of_mul_nonneg_right (a:=((i:ℝ)+s)) _ (by positivity)
      linarith [show 0 ≤ ((h:ℝ)+1)*Δ h v (i+1) by positivity]
    refine ⟨hv,?_⟩
    have hz : 4*h ≤ (i+l)*(i+l) := le_trans (by omega : 4*h ≤ (i+1)*(i+1))
        (Nat.mul_le_mul (by omega) (by omega))
    have hg := F_back (by omega : 1 ≤ i+l) hz
    rw [show i+1+l=i+l+1 by omega] at hd
    have hx : 0 ≤ F (i+l+1) h :=
      (F_bound (by omega : 1 ≤ i+l+1)
        (hz.trans (Nat.mul_le_mul (by omega) (by omega)))).1.le
    have hscale : 4*((h:ℝ)+1) ≤ ((i:ℝ)+1)*(i+1) := by exact_mod_cast hh
    have hscale' : 4*((h:ℝ)+1) ≤ (↑(i+l:ℕ):ℝ)*(↑(i+1:ℕ)+1:ℝ) := by
      refine hscale.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact_mod_cast (show i+1 ≤ i+l by omega)
      · push_cast; linarith
    have hp' : ((h:ℝ)+1)*Δ h v (i+1) ≤ F (i+l) (h+1) := by
      nlinarith only [hg,mul_le_mul_of_nonneg_right hscale' hc,
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (i+l))]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    nlinarith only [mul_le_mul_of_nonneg_right hs' hv, hp', hp, hb]

def reduced (l j i : ℕ) : ℝ := ((i.factorial:ℝ)/(i+j).factorial)*f (i+l)

theorem reduced_succ (l j i : ℕ) :
    ((i:ℝ)+↑(j+1:ℕ))*reduced l (j+1) i = reduced l j i := by
  unfold reduced
  rw [show i+(j+1)=i+j+1 by omega,Nat.factorial_succ (i+j)]
  push_cast
  field_simp
  ring

theorem reduced_fits {l : ℕ} (hl : 1 ≤ l) (j : ℕ) : Fits l (reduced l j) := by
  induction j with
  | zero =>
    have he : reduced l 0 = fun i => f (i+l) := by
      funext i
      simp [reduced, Nat.factorial_ne_zero]
    intro i h hi hh
    rw [he, shift]
    exact ⟨(F_bound (by omega : 1 ≤ i+l)
      (hh.trans (Nat.mul_le_mul (by omega) (by omega)))).1.le,le_rfl⟩
  | succ j ih =>
    intro i h hi hh
    obtain ⟨hp,hq⟩ := new_factor hl (by omega : 1 ≤ j+1) ih (reduced_succ l j) i h hi hh
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    exact ⟨hp,by nlinarith⟩

theorem reduced_bound {l i h : ℕ} (hl : 1 ≤ l) (hi : 1 ≤ i)
    (hh : 4*h ≤ (i+1)*(i+1)) :
    ((i:ℝ)+1)*Δ h (reduced l l) i ≤ 2*F (i+l) h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  exact (new_factor hl hl (reduced_fits hl j) (reduced_succ _ j) i h hi hh).2

end
#print axioms cone_pow
#print axioms reduced_bound
end E68.Quad
