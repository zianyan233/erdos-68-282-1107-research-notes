import PrismJet
import SlideRead
namespace E68.Prism
open E68.Coupled E68.Slide E68.Differences Polynomial Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem read_phi (n h : ℕ) : Reads (sphi n h) (Bridge.phi n h h) :=
  (Bridge.phi_sum n h).congr_fun (fun m => by rw [sphi_at,hc_real])
theorem read_Dphi (n h : ℕ) : Reads (δ (sphi n h)) (Bridge.phi n h (h+1)) :=
  (Bridge.phi_Dsum n h).congr_fun (fun m => by rw [at_δ,sphi_at,Rat.cast_mul,
    Rat.cast_natCast,hc_real])

theorem read_ec (n : ℕ) {k : ℕ} (hk : 1≤k) :
    HasSum (fun j => (↑(ec n j:ℚ):ℝ)^k) (1+r k n) := by
  rw [←hasSum_nat_add_iff' 1,sum_range_one,ec_zero,Rat.cast_one,one_pow,add_sub_cancel_left]
  exact (sum_piece hk n).hasSum.congr_fun (fun t => by simp [piece,ec])
theorem read_se (n : ℕ) : Reads (se n) (1+r 1 n) :=
  (read_ec n (le_refl 1)).congr_fun (fun m => by rw [se_at,pow_one])

theorem read_sb (n : ℕ) : Reads (sb n) (1+r 2 n) := by
  have he : Function.Injective (fun j : ℕ => 2*j) := by intro i j h;dsimp only at h;omega
  apply (he.hasSum_iff _).mp
  · apply (read_ec n (by decide : 1≤2)).congr_fun
    intro j
    rw [Function.comp_apply,sb_even,Rat.cast_pow]
  · intro j hj
    have hh : j=2*(j/2)+1 := by
      by_contra h
      exact hj ⟨j/2,by dsimp only;omega⟩
    rw [hh,sb_odd,Rat.cast_zero]

def wval (n : ℕ) : ℝ := ∑' j, (ec n j:ℝ)*(ec n (j+1):ℝ)
theorem read_sw (n : ℕ) : Reads (sw n) (wval n) := by
  have he : Function.Injective (fun j : ℕ => 2*j+1) := by intro i j h;dsimp only at h;omega
  have hm : Summable (fun j => (ec n j:ℝ)*(ec n (j+1):ℝ)) := by
    apply Summable.of_nonneg_of_le _ _ (read_ec n (le_refl 1)).summable
    · intro j;simp only [ec];push_cast;positivity
    · intro j;rw [pow_one]
      apply mul_le_of_le_one_right
      · simp only [ec];push_cast;positivity
      · simp only [ec];push_cast
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n (j+1)))
          (by positivity)
  apply (he.hasSum_iff _).mp
  · apply hm.hasSum.congr_fun
    intro j
    rw [Function.comp_apply,sw_odd,Rat.cast_mul]
  · intro j hj
    have hh : j=2*(j/2) := by
      by_contra h;exact hj ⟨j/2,by dsimp only;omega⟩
    rw [hh,sw_even,Rat.cast_zero]

def pval (n h : ℕ) : ℝ := Bridge.K n h h
def dval (n h : ℕ) : ℝ := (Bridge.b n h:ℝ)*pval n h-Bridge.K n h (h+1)
theorem dval_eq (n h : ℕ) :
    dval n h = (↑(eval 1 (D (Bridge.scaleP (n+h) h)):ℚ):ℝ) := by
  rw [dval,pval,Bridge.K1,D,eval_mul,eval_X,one_mul];ring

theorem read_block {f : Series} {w : ℝ} (hf : Reads f w) (n h : ℕ) :
    Reads (f*spr (n+h) h) (w*pval n h) ∧ Reads (f*δ (spr (n+h) h)) (w*dval n h) := by
  constructor
  · rw [mul_comm,mul_comm w,pval,Bridge.K0]
    exact hf.scale _
  · rw [mul_comm,mul_comm w,dval_eq,spr,δ_poly]
    exact hf.scale _

def values (n h : ℕ) : Fin 10 → ℝ :=
  ![pval n h,dval n h,Bridge.phi n h h,Bridge.phi n h (h+1),
    (1+r 1 n)*pval n h,(1+r 1 n)*dval n h,
    (1+r 2 n)*pval n h,(1+r 2 n)*dval n h,
    wval n*pval n h,wval n*dval n h]

theorem read_star (n h : ℕ) : ∀ i, Reads (star n h i) (values n h i) := by
  have h₀ := read_block reads_one n h
  rw [one_mul,one_mul,one_mul,one_mul] at h₀
  have h₁ := read_block (read_se n) n h
  have h₂ := read_block (read_sb n) n h
  have h₃ := read_block (read_sw n) n h
  intro i
  fin_cases i
  · exact h₀.1
  · exact h₀.2
  · exact read_phi n h
  · exact read_Dphi n h
  · exact h₁.1
  · exact h₁.2
  · exact h₂.1
  · exact h₂.2
  · exact h₃.1
  · exact h₃.2

end
#print axioms read_star
end E68.Prism
