import ArcCut
namespace E68.Arc
open Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1500000
variable {m n : ℕ} {c : ℚ}

theorem rest (hm : 1 ≤ m) (hn : 3 ≤ n) :
    0 < (n.factorial:ℝ)*(S-(cut m n:ℝ)) ∧
    (n.factorial:ℝ)*(S-(cut m n:ℝ)) < 2*n+3 := by
  obtain ⟨h1,h2⟩ := trueBound hn
  let f (i : ℕ) := (n.factorial:ℝ)*(dropOne n i:ℝ)
  have hs (i : ℕ) (hi : i ∈ band m n) : 0 < f i ∧ f i ≤ 2 := by
    have := (mem_filter.mp hi).2
    exact dropBound (by omega)
  have hl := sum_nonneg (s:=band m n) (f:=f) (fun i hi => (hs i hi).1.le)
  have hu : ∑ i ∈ band m n, f i ≤ 2*(n:ℝ)+2 := by
    apply le_trans (sum_le_sum (fun i hi => (hs i hi).2))
    have h : (band m n).card ≤ n+1 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    rw [sum_const,nsmul_eq_mul]
    linarith only [show ((band m n).card:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast h]
  rw [cut,Rat.cast_sub,Rat.cast_sum,sub_sub_eq_add_sub,add_sub_right_comm,mul_add,mul_sum]
  unfold f at hl hu
  constructor <;> linarith

def tag (m n : ℕ) (c : ℚ) := (n.factorial:ℚ)*(c-cut m n)
def cross (m n : ℕ) (c : ℚ) := (c-(cut m n-1/(n.factorial:ℚ)))/(c-cut m n)

theorem project (m n : ℕ) (c : ℚ) :
    cross m n c = (tag m n c + 1) / tag m n c := by
  unfold cross tag
  rw [show c - (cut m n - 1 / (n.factorial:ℚ)) =
      ((n.factorial:ℚ) * (c-cut m n) + 1) / (n.factorial:ℚ) by field_simp;ring]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem cap (hm : 1 ≤ m) (hn : 3 ≤ n)
    (hc : (c:ℝ) = ∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) :
    (tag m n c).den < size (cross m n c) ∧
    size (cross m n c) < (tag m n c).den * (2*(n:ℝ)+4) := by
  obtain ⟨h1,h2⟩ := rest hm hn
  have h3 : (tag m n c:ℝ) = (n.factorial:ℝ)*(S-(cut m n:ℝ)) := by
    rw [tag,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,hc,S]
  rw [←h3] at h1 h2
  have ht : tag m n c ≠ 0 := by intro h;rw [h,Rat.cast_zero] at h1;exact lt_irrefl _ h1
  rw [project,ratio _ ht,abs_of_pos (by linarith : 0 < (tag m n c:ℝ)+1),
    abs_of_pos h1,max_eq_left (by linarith)]
  have hd : 0 < ((tag m n c).den:ℝ) := by exact_mod_cast Rat.den_pos _
  constructor
  · exact lt_mul_of_one_lt_right hd (by linarith)
  · exact mul_lt_mul_of_pos_left (by linarith) hd

#print axioms rest
#print axioms project
#print axioms cap
end
end E68.Arc
