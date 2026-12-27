import StrictStep
namespace E68.Strict
open Nat Filter Topology Finset
noncomputable section
set_option maxHeartbeats 850000

def Stable (s : St) : Prop := Good s ∧ (5 ≤ b s ∨ 5 ≤ b (adv s))
def orbit (s : St) : ℕ → St
  | 0 => s
  | n+1 => adv (orbit s n)

theorem stable_step {s : St} (h : Stable s) : Stable (adv s) := by
  have hx := next_b h.1
  have hy := h.2
  refine ⟨⟨(h.1.1.trans (growA h.1).le), (strict_bounds h.1).1, by omega⟩,?_⟩
  by_cases hb : 5 ≤ b (adv s)
  · exact Or.inl hb
  have ht := rebound h.1 (by omega) (by omega)
  exact Or.inr (by omega)

theorem stable_orbit {s : St} (h : Stable s) (n : ℕ) : Stable (orbit s n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact stable_step ih

theorem propagate {s : St} (h : Stable s) (N j : ℕ) (hj : N ≤ j) :
    b (orbit s N) ≤ b (orbit s j)+1 := by
  let v := fun n => b (orbit s n)
  have hl : ∀ n : ℕ, v n ≤ v (n+1)+1 := fun n => next_b (stable_orbit h n).1
  have hr : ∀ n, v (n+1) < v n → v n + 1 < v (n+2) := by
    intro n hn
    have hs := stable_orbit h n
    have he : 5 ≤ v n ∨ 5 ≤ v (n+1) := hs.2
    apply rebound hs.1 _ hn
    change 5 ≤ v n
    omega
  have hp : v N ≤ v j ∨ (v N ≤ v j+1 ∧ v N ≤ v (j+1)) := by
    induction j, hj using Nat.le_induction with
    | base => exact Or.inl le_rfl
    | succ j hj ih =>
      have hx := hl j
      by_cases hle : v (j+1)<v j
      · have hu : v j+1 < v (j+1+1) := hr j hle
        omega
      · omega
  change v N ≤ v j + 1
  omega

theorem dichotomy {s : St} (hs : Stable s) :
    Tendsto (fun n => b (orbit s n)) atTop atTop ∨
      ∃ p ≥ 4, ∃ N : ℕ, ∀ n ≥ N, b (orbit s n) = p := by
  let v := fun n => b (orbit s n)
  by_cases hx : BddAbove (Set.range v)
  · obtain ⟨N,hN⟩ := Nat.sSup_mem (Set.range_nonempty v) hx
    have hb : ∀ t, v t ≤ v N := fun t => hN.symm ▸ le_csSup hx (Set.mem_range_self t)
    refine Or.inr ⟨v N,(stable_orbit hs N).1.2.2,N,?_⟩
    intro n h
    change v n = v N
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n _ ih =>
      have h1 := hb (n+1)
      by_contra hn
      have ht : v (n+1) < v n := by omega
      have hv := stable_orbit hs n
      have he : 5 ≤ v n ∨ 5 ≤ v (n+1) := hv.2
      have h5 : 5 ≤ v n := by omega
      have h2 : v n+1 < v (n+2) := rebound hv.1 h5 ht
      have h3 := hb (n+2)
      omega
  · apply Or.inl
    rw [tendsto_atTop]
    intro x
    have hh : ∃ N, x < v N := by
      by_contra! hu
      exact hx ⟨x,by rintro _ ⟨j,rfl⟩; exact hu j⟩
    obtain ⟨N,hN⟩ := hh
    filter_upwards [eventually_ge_atTop N] with j hj
    have hg : v N ≤ v j + 1 := propagate hs N j hj
    change x ≤ v j
    omega

def tailVal (s : St) := s.y / (s.A:ℝ)
def atom (s : St) (n : ℕ) : ℝ := 1 / (((orbit s (n+1)).A:ℝ) - 1)

theorem one_step {s : St} (hs : Good s) :
    tailVal s - tailVal (adv s) = 1 / (((adv s).A:ℝ)-1) := by
  have ha : (16:ℝ) ≤ s.A := by exact_mod_cast hs.1
  have hb : (4:ℝ) ≤ b s := by exact_mod_cast hs.2.2
  have hu : 0 < (b s:ℝ) - d s := by linarith [(d_bounds hs).2]
  have ht : (0:ℝ) < s.A := by linarith
  have hv : (0:ℝ) < b s := by linarith
  have hw : 0 < (s.A:ℝ) * b s - 1 := by nlinarith
  unfold tailVal adv
  simp only [Nat.cast_mul]
  field_simp
  unfold d
  field_simp
  ring

theorem prod_grows {s : St} (hs : Stable s) (n : ℕ) : n+16 ≤ (orbit s n).A := by
  induction n with
  | zero => exact hs.1.1
  | succ n ih =>
    have hh : (orbit s n).A < (orbit s (n+1)).A := growA (stable_orbit hs n).1
    omega

theorem represent {s : St} (hs : Stable s) : HasSum (atom s) (tailVal s) := by
  have h1 : ∀ n, 0 ≤ atom s n := by
    intro n
    have h1 : (1:ℝ) ≤ (orbit s (n+1)).A := by
      exact_mod_cast (show 1 ≤ (orbit s (n+1)).A by have := prod_grows hs (n+1); omega)
    exact one_div_nonneg.mpr (sub_nonneg.mpr h1)
  have h2 : ∀ n : ℕ, ∑ i ∈ range n, atom s i = tailVal s - tailVal (orbit s n) := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have hp : tailVal (orbit s n) - tailVal (orbit s (n+1)) = atom s n :=
        one_step (stable_orbit hs n).1
      rw [sum_range_succ, ih,← hp]
      ring
  have ht : Tendsto (fun n : ℕ => (↑(n+16:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 16))
  have hr : Tendsto (fun n => tailVal (orbit s n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ht
    · exact Eventually.of_forall fun n => div_nonneg (stable_orbit hs n).1.2.1.le
          (Nat.cast_nonneg _)
    · apply Eventually.of_forall
      intro n
      rw [← one_div]
      apply le_trans (div_le_div_of_nonneg_right (small (stable_orbit hs n).1)
        (Nat.cast_nonneg (α:=ℝ) (orbit s n).A))
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast prod_grows hs n)
  rw [hasSum_iff_tendsto_nat_of_nonneg h1]
  simp only [h2]
  simpa using (tendsto_const_nhds (x:=tailVal s)).sub hr

def initial (m : ℕ) : St := ⟨m.factorial,2/(2*(m:ℝ)+1)⟩

theorem first {m : ℕ} (hm : 4 ≤ m) :
    b (initial m) = m+1 ∧ Stable (initial m) := by
  have ha : 16 ≤ m.factorial := (by decide : 16 ≤ (4:ℕ).factorial).trans (Nat.factorial_le hm)
  have hd : 1/(m.factorial:ℝ) ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)
  have he : b (initial m) = m+1 := by
    unfold b d initial
    simp only
    congr 1
    rw [Nat.floor_eq_iff (by positivity),show 1/(2/(2*(m:ℝ)+1))=(2*(m:ℝ)+1)/2 by field_simp]
    constructor <;> linarith [show 0 < 1/(m.factorial:ℝ) by positivity]
  refine ⟨he,⟨ha,?_,by omega⟩,Or.inl (by omega)⟩
  simp only [initial]
  positivity

theorem rational_tail {m : ℕ} (hm : 4 ≤ m) :
    HasSum (atom (initial m)) (↑((2:ℚ) / ((2*(m:ℚ)+1)*m.factorial)):ℝ) ∧
    (Tendsto (fun n => b (orbit (initial m) n)) atTop atTop ∨
      ∃ p ≥ 4, ∃ N : ℕ, ∀ n ≥ N, b (orbit (initial m) n) = p) := by
  have h := (first hm).2
  refine ⟨?_,dichotomy h⟩
  convert represent h using 1
  unfold tailVal initial
  push_cast
  field_simp

end
#print axioms rational_tail
#print axioms dichotomy
#print axioms represent
#print axioms first
end E68.Strict
