import MirrorBase

namespace E68.Mirror
open E68.Differences E68.Transfer E68.Hyper E68.Stair Finset
noncomputable section
set_option maxHeartbeats 1050000

def Tiny (e : ℕ → ℤ) := ∀ n, 3 ≤ n → |e n| ≤ 1
def item (e : ℕ → ℤ) (n t : ℕ) := (e (n+(t+1)):ℝ)*piece 1 t n
def σ (e : ℕ → ℤ) (n : ℕ) := ∑' t, item e n t

variable {e : ℕ → ℤ}
theorem item_bound (he : Tiny e) {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ‖item e n t‖ ≤ piece 1 t n := by
  rw [Real.norm_eq_abs,item,abs_mul,abs_of_pos
    (show 0 < piece 1 t n from piece_posdif (by decide) t 0 n)]
  apply mul_le_of_le_one_left (show 0 ≤ piece 1 t n from (piece_posdif (by decide) t 0 n).le)
  exact_mod_cast he _ (by omega : 3 ≤ n+(t+1))

theorem item_sum (he : Tiny e) {n : ℕ} (hn : 2 ≤ n) :
    Summable (item e n) :=
  (sum_piece (by decide : 1 ≤ 1) n).of_norm_bounded (item_bound he hn)

theorem σbound (he : Tiny e) {n : ℕ} (hn : 2 ≤ n) :
    |σ e n| ≤ r 1 n := by
  rw [←Real.norm_eq_abs]
  exact tsum_of_norm_bounded (sum_piece (by decide : 1 ≤ 1) n).hasSum (item_bound he hn)

theorem σstep (he : Tiny e) {n : ℕ} (hn : 2 ≤ n) :
    σ e (n+1) + e (n+1) = ((n:ℝ)+1)*σ e n := by
  rw [σ,σ,(item_sum he hn).tsum_eq_zero_add, mul_add,←tsum_mul_left]
  have hi : ((n:ℝ)+1) * item e n 0 = e (n+1) := by
    rw [item,piece_zero,pow_one]
    field_simp
  rw [hi,add_comm]
  congr 1
  apply tsum_congr
  intro t
  simp only [item,piece,pow_one,show n+1+(t+1)=n+(t+1+1) by omega]
  rw [Nat.factorial_succ n,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem σtwo (he : Tiny e) :
    HasSum (fun t : ℕ => (e (t+3):ℝ)/(t+3).factorial) (σ e 2/2) := by
  apply ((item_sum he (le_refl 2)).hasSum.div_const 2).congr_fun
  intro t
  simp only [item,piece,pow_one,show 2+(t+1)=t+3 by omega]
  rw [show Nat.factorial 2=2 by decide,Nat.cast_ofNat]; ring

theorem σunique (he : Tiny e) (b : ℕ → ℝ)
    (hb : ∀ n, 2 ≤ n → |b n| ≤ r 1 n)
    (hr : ∀ n, 2 ≤ n → b (n+1)+e (n+1)=((n:ℝ)+1)*b n) :
    b 2 = σ e 2 := by
  let a := |b 2 - σ e 2|
  have hw (n : ℕ) (hn : 2 ≤ n) : ((n:ℝ)-1)*a ≤ |b n - σ e n| := by
    induction n,hn using Nat.le_induction with
    | base => norm_num [a]
    | succ n hn ih =>
      have hh : b (n+1) - σ e (n+1) = ((n:ℝ)+1)*(b n - σ e n) := by
        linarith [hr n hn,σstep he hn]
      rw [hh,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1),Nat.cast_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity))
      rw [←mul_assoc]
      have hc : (2:ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  by_contra ht
  have hp : 0 < a := abs_pos.mpr (sub_ne_zero.mpr ht)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a+2)
  have hk : (2:ℝ) ≤ n := by linarith [show 0 < 1/a by positivity]
  have hk' : 2 ≤ n := by exact_mod_cast hk
  have hlt : 1 < ((n:ℝ)-1)*a := (div_lt_iff₀ hp).mp (by linarith)
  have hm := abs_sub (b n) (σ e n)
  linarith [hw n hk',hb n hk',σbound he hk',ρhalf hk']

#print axioms σbound
#print axioms σstep
#print axioms σtwo
#print axioms σunique
end
end E68.Mirror
