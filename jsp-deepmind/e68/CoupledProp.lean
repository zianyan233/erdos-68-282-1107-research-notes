import CoupledJet

/-! 不需要解矩阵：先除掉每个常数谱权，再使常数项断言沿系数传播。 -/
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] {r : ℕ}

def passed (S : Sys ι) (Q : Row ι) : ℕ → Row ι
  | 0 => Q
  | m+1 => flow S (passed S Q m) + C (m:ℚ) • passed S Q m

theorem passed_zero (S : Sys ι) (Q : Row ι) (j : ι) {m : ℕ} (h : S.wt j < m) :
    (passed S Q m j).coeff 0 = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [passed, Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeff_add,flow_zero,coeff_C_mul]
    rcases (by omega : S.wt j < m ∨ S.wt j = m) with hl|he
    · rw [ih hl];ring
    · rw [he];ring

theorem passed_jet {G : ι → Series} {S : Sys ι} (hg : solves S G)
    (Q : Row ι) (n m : ℕ) :
    PowerSeries.coeff n (jet G (passed S Q m)) =
      (n.ascFactorial m:ℚ) * PowerSeries.coeff n (jet G Q) := by
  induction m with
  | zero => simp [passed]
  | succ m ih =>
    rw [passed,jet_add,jet_scale,map_add,jet_flow hg,Polynomial.coe_C,
      PowerSeries.coeff_C_mul,ih,Nat.ascFactorial_succ]
    push_cast;ring

theorem passed_good {S : Sys ι} {U : Fin r → Row ι} {J : Fin r → ι}
    (he : (cut U J).det ≠ 0) (hf : ∀ i, good U J (flow S (U i)))
    {Q : Row ι} (hq : good U J Q) (m : ℕ) : good U J (passed S Q m) := by
  induction m with
  | zero => exact hq
  | succ m ih => rw [passed]; exact (ih.flow_closed he hf).add (ih.scale _)

theorem propagate {G : ι → Series} {S : Sys ι} (hg : solves S G)
    {U : Fin r → Row ι} {J : Fin r → ι}
    (he : (cut U J).det ≠ 0) (hf : ∀ i, good U J (flow S (U i)))
    (hz : ∀ Q, good U J Q → PowerSeries.coeff 0 (jet G Q) = 0) :
    ∀ n Q, good U J Q → PowerSeries.coeff n (jet G Q) = 0 := by
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
    intro Q hq
    let m := (∑ j, S.wt j) + 1
    have hb (j : ι) : S.wt j < m := Nat.lt_succ_of_le
      (single_le_sum (f:=S.wt) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have hd (j : ι) : X ∣ passed S Q m j := X_dvd_iff.mpr (passed_zero S Q j (hb j))
    choose a ha using hd
    have heq : passed S Q m = (X:Poly) • a := by funext i; rw [Pi.smul_apply, smul_eq_mul, ha]
    have hh := passed_good he hf hq m
    rw [heq] at hh
    have h1 := ih a ((good.scale_iff X_ne_zero).mp hh)
    have h2 := passed_jet hg Q (n+1) m
    rw [heq,jet_scale,Polynomial.coe_X,PowerSeries.coeff_succ_X_mul,h1] at h2
    have hx : ((n+1).ascFactorial m:ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ascFactorial_pos n m).ne'
    exact (mul_eq_zero.mp h2.symm).resolve_left hx

#print axioms passed_jet
#print axioms propagate
end
end E68.Coupled
