import PrismRead
namespace E68.Prism
open E68.Coupled E68.Slide E68.Differences E68.Bridge Finset
noncomputable section
set_option maxHeartbeats 2100000

def signal (n h : ℕ) (t : ℤ) (m : ℕ) : Fin 10 → ℤ :=
  let x := I n h h t m
  let y := I n h (h+1) t m
  let d := (den n h:ℤ) * (-1:ℤ)^h
  let a₀ := (num n h:ℤ)*((b n h:ℤ)*x-y)
  let a₁ := -(num n h:ℤ)*x
  ![0,0,d*y,d*x,a₀,a₁,-a₀,-a₁,0,0]

theorem signal_ne {n h m : ℕ} (hh : h+h≤n) (t : ℤ)
    (ht : I n h h t m ≠ 0 ∨ I n h (h+1) t m ≠ 0) :
    signal n h t m ≠ 0 := by
  have hd : (den n h:ℤ) ≠ 0 := by
    have he := den_eq hh
    have hn : den n h ≠ 0 := by
      intro hz;rw [hz,mul_zero] at he;exact (Nat.factorial_ne_zero n) he.symm
    exact_mod_cast hn
  have he := mul_ne_zero hd (pow_ne_zero h (show (-1:ℤ)≠0 by norm_num))
  intro hz
  rcases ht with hx|hy
  · exact mul_ne_zero he hx (congrFun hz 3)
  · exact mul_ne_zero he hy (congrFun hz 2)

theorem signal_sum (n h : ℕ) (t : ℤ) (m : ℕ) :
    (∑ i, (signal n h t m i:ℝ)*values n h i) =
    row n h t m (r 1 n-r 2 n) := by
  simp [Fin.sum_univ_succ,signal,values,pval,dval,row,Bridge.F,pow_succ]
  ring

theorem true_tail {n h : ℕ} (hn : 1≤n) (hh : h+h≤n) (t : ℤ) {m : ℕ} (hm : 0<m) :
    signal n h t m ≠ 0 ∧
    (∑ i, (signal n h t m i:ℝ)*values n h i) =
      den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
        (t - (m:ℝ)*E68.Quad.c n - m * gap n 1/(n.factorial:ℝ)^2) :=
  ⟨signal_ne hh _ (nontrivial n h t hm),(signal_sum n h t m).trans (real_row hn hh t m)⟩

theorem forced {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n h : ℕ} (hn : 2 ≤ n) (hh : h+h ≤ n) :
    ∃ t : ℤ, let m := q.den * E68.Transfer.stripped n
             signal n h t m ≠ 0 ∧
             (∑ i, (signal n h t m i:ℝ)*values n h i) =
               den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
                 (-(m:ℝ)*gap n 1/(n.factorial:ℝ)^2) := by
  obtain ⟨t,ht,he⟩ := Bridge.original hq hn hh
  exact ⟨t,signal_ne hh _ ht,(signal_sum n h t _).trans he⟩

end
#print axioms true_tail
#print axioms forced
end E68.Prism
