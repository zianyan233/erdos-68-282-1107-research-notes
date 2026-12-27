import PartGrowth

namespace E68.Part
open Finset
noncomputable section
set_option maxHeartbeats 900000

theorem tri_unique {k : ℕ} {I : Finset ℕ} (hi : Obj (tri k) k 1 I) : I = Icc 2 (k+1) := by
  apply eq_of_subset_of_card_le _ (by rw [sum_card,hi.1])
  intro t ht
  refine mem_Icc.mpr ⟨hi.2.2.1 t ht,?_⟩
  have hh : 0 < k := hi.1 ▸ card_pos.mpr ⟨t,ht⟩
  obtain _|k := k
  · omega
  have hp : Obj (total (I.erase t)) k 1 (I.erase t) :=
    ⟨by rw [card_erase_of_mem ht,hi.1];omega,rfl,
      fun i hh => hi.2.2.1 _ (mem_of_mem_erase hh),fun i h2 h1 => by omega⟩
  have hs := shortest hp
  have he : t + total (I.erase t) = tri (k+1) := by
    rw [← hi.2.1];exact add_sum_erase I (fun i => i) ht
  rw [tri_succ] at he;omega

theorem peak_eq (k : ℕ) : A (tri k) k = w (Icc 2 (k+1)) := by
  have hm : family (tri k) k 1 = {Icc 2 (k+1)} := by
    ext I
    rw [member,mem_singleton]
    refine ⟨tri_unique,?_⟩
    rintro rfl
    exact ⟨sum_card _,rfl,fun t ht => (mem_Icc.mp ht).1,fun i h2 h1 => by omega⟩
  rw [A,weight,hm,sum_singleton]

def peak (p q : ℚ) (k : ℕ) := top p q (tri k) k

theorem peak_pos {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    0 < peak p q k := by
  rw [peak,top,peak_eq]
  have ha := wpos (Icc 2 (k+1))
  have hh : 0 < k := hk
  positivity

theorem peak_down {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 4 ≤ k) :
    60*peak p q (k+1) ≤ peak p q k := by
  have he : Icc 2 (k+1+1) = insert (k+2) (Icc 2 (k+1)) := by ext i;simp;omega
  have hf : (120:ℚ) ≤ (k+2).factorial := by
    have hh : 120 ≤ (k+2).factorial :=
      le_trans (show 120 ≤ Nat.factorial 5 by decide) (Nat.factorial_le (by omega))
    exact_mod_cast hh
  have hh : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hw := wpos (Icc 2 (k+1))
  rw [peak,peak,top,top,peak_eq,peak_eq,he,w,prod_insert (by simp)]
  change 60*((p+q*↑(k+1:ℕ))*(1/((k+2).factorial:ℚ)*w (Icc 2 (k+1)))) ≤ _
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw.le
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ p+q*k),
    mul_le_mul_of_nonneg_left hh hq.le]

theorem fall (k : ℕ) (hk : 4 ≤ k) : rate k 1 ≤ 1/2 := by
  rw [rate,ite_eq_right (by omega)]
  have hh : 1/(↑(k+2:ℕ):ℚ) ≤ 1/6 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 6 ≤ k+2))
  norm_num at hh ⊢;linarith

theorem cap {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 4 ≤ k) (j : ℕ) :
    top p q (tri k+j) k ≤ (1/2)^j * peak p q k := by
  have h := descend (le_refl (tri k)) 1 j
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ p+q*k)).trans
  rw [mul_left_comm,peak,top]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rate_nn _ _) (fall _ hk) _)
    (peak_pos hp hq (by omega)).le

end
#print axioms peak_eq
#print axioms peak_down
#print axioms cap
end E68.Part
