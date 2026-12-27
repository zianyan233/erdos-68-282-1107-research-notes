import TelPositive

namespace E68.Telescope
open Finset Filter E68.Hyper
noncomputable section
set_option maxHeartbeats 1100000

def cut (M n : ℕ) : ℕ := M / ((n+2).factorial - 1)
def fee (M n : ℕ) : ℝ := (cut M n:ℝ)/(n+2).factorial
def phase (M : ℕ) : ℝ := M*(E-2) + ∑' n, fee M n
def data (M : ℕ) (u : ℤ) : ℕ → ℤ
  | 0 => M
  | 1 => M+u
  | n+2 => -(cut M n:ℤ)

theorem fee_sum (M : ℕ) : Summable (fee M) := by
  apply summable_of_ne_finset_zero (s:=range M)
  intro n hn
  have h := Nat.self_le_factorial (n+2)
  have hm : M < (n+2).factorial-1 := by rw [mem_range] at hn;omega
  simp [fee,cut,Nat.div_eq_of_lt hm]

theorem data_sum (M : ℕ) (u : ℤ) :
    HasSum (cost (data M u)) (E*M-(phase M-u)) := by
  rw [← hasSum_nat_add_iff' 2]
  have he : (∑ n ∈ range 2, cost (data M u) n) = 2*(M:ℝ)+u := by
    simp [cost,data,Finset.sum_range_succ]
    ; ring
  rw [he,phase,show E*M-(M*(E-2)+(∑' n,fee M n)-u)-(2*M+u) =
    -(∑' n,fee M n) by ring]
  refine (fee_sum M).hasSum.neg.congr_fun ?_
  intro n;simp [cost,data,fee,neg_div]

theorem data_bound (M : ℕ) (u : ℤ) (n : ℕ) : |data M u n| ≤ M+|u| := by
  match n with
  | 0 => simp [data]
  | 1 => simpa [data] using (abs_add_le (M:ℤ) u)
  | n+2 =>
    have h : (cut M n:ℤ) ≤ M := by exact_mod_cast Nat.div_le_self _ _
    simp only [data,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) (cut M n))]
    exact h.trans (le_add_of_nonneg_right (abs_nonneg _))

def Cert (M : ℕ) (u : ℤ) (p : ℕ → ℤ) : Prop :=
  (∃ b D, p = series b D) ∧ p 0 = M ∧ p 1 = (M:ℤ)+u ∧
  HasSum (cost p) (E*M) ∧ ∀ n, -(cut M n:ℤ) ≤ p (n+2)

theorem build_poly (b : ℕ → ℤ) (D M : ℕ) : ∃ a d, build b D M = series a d := by
  let a := fun j => if j=D then top b D M else b j
  refine ⟨a,D+1,?_⟩
  funext n
  have eq : series a D n = series b D n := by
    apply sum_congr rfl
    intro j hj
    simp [a,(mem_range.mp hj).ne]
  rw [extend,eq,build]
  simp [a]

theorem of_phase {M : ℕ} {u : ℤ} (hy : (u:ℝ) < phase M) :
    ∀ᶠ D : ℕ in atTop, Cert M u (build (coeff (data M u)) D M) := by
  have h := eventually_high (M:=M) (data_bound M u) (data_sum M u) (by linarith)
  filter_upwards [h,eventually_ge_atTop 2] with D hd ht
  refine ⟨build_poly _ _ _,build_eq _ (by omega) _,build_eq _ (by omega) _,build_sum _ _ _,?_⟩
  intro n
  by_cases hl : n+2 < D
  · rw [build_eq _ hl];exact le_rfl
  · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (hd _ (by omega)).le

theorem zeros {b : ℕ → ℤ} {D : ℕ} (h : ∀ᶠ n : ℕ in atTop, series b D n = 0) :
    ∀ n, series b D n = 0 := by
  induction D generalizing b with
  | zero => simp [series]
  | succ D ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    have ht : ∀ᶠ n : ℕ in atTop, series (fun j => b (j+1)) D n = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh := next b D n
      rw [hN _ (by omega),hN _ hn] at hh
      omega
    have hf : ∀ n, series b (D+1) n = series b (D+1) 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n hh => rw [next,ih ht,add_zero,hh]
    exact fun n => (hf n).trans ((hf N).symm.trans (hN N le_rfl))

theorem to_phase {M : ℕ} {u : ℤ} {p : ℕ → ℤ} (hm : 0 < M)
    (hc : Cert M u p) : (u:ℝ) < phase M := by
  obtain ⟨⟨b,D,rfl⟩,h0,h1,hs,hp⟩ := hc
  have he : ∀ n, data M u n ≤ series b D n := by
    intro n
    match n with
    | 0 => exact h0.ge
    | 1 => exact h1.ge
    | n+2 => exact hp n
  have hx : ∃ n, data M u n < series b D n := by
    by_contra! hn
    have ht : ∀ᶠ n : ℕ in atTop, series b D n = 0 := by
      filter_upwards [eventually_ge_atTop (M+2)] with n hn'
      rw [le_antisymm (hn n) (he n)]
      obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
      have hl : M < (k+2).factorial-1 := by have := Nat.self_le_factorial (k+2);omega
      simp [data,cut,Nat.div_eq_of_lt hl]
    have hh := zeros ht 0
    omega
  obtain ⟨n,hn⟩ := hx
  have ha := (hs.sub (data_sum M u))
  have hh : 0 < ∑' i, (cost (series b D) i-cost (data M u) i) := by
    refine ha.summable.tsum_pos (fun i => sub_nonneg.mpr ?_) n (sub_pos.mpr ?_)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast he i) (by positivity)
    · exact div_lt_div_of_pos_right (by exact_mod_cast hn) (by positivity)
  rw [ha.tsum_eq] at hh
  linarith

theorem attainable {M : ℕ} (hm : 0 < M) (u : ℤ) :
    (∃ p, Cert M u p) ↔ (u:ℝ) < phase M := by
  refine ⟨fun ⟨_,h⟩ => to_phase hm h,fun h => ?_⟩
  obtain ⟨D,hD⟩ := (of_phase h).exists
  exact ⟨_,hD⟩

end
#print axioms of_phase
#print axioms to_phase
#print axioms attainable
end E68.Telescope
