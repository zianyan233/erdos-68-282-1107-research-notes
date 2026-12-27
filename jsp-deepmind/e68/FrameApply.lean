import FrameEval
import FrameUnit
import FrameShear

namespace E68.Frame
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1500000

def col (k q : ℕ) (i : Fin k) := (q:ℝ)*I k i.val

theorem form_value {k r t p q : ℕ} (hc : q*t.factorial = p*r.factorial^k)
    (i : Fin (k+1)) :
    form (col k q) (scl (p:ℤ) (unitB k r t) i) =
    q*(dot k r (sIdx t i) (i.val-1) -
       (Y k r (sIdx t i) (i.val-1):ℝ)/(r.factorial:ℝ)^k) := by
  let U := unitB k r t
  have he : t.factorial*(U i 0:ℝ) = -(Y k r (sIdx t i) (i.val-1):ℝ) := by
    have hh := congrArg (fun (M : Mat k) => M i 0) (unitB_eq k r t)
    simp only [scl,updateCol_self,Pi.smul_apply,smul_eq_mul,raw_first] at hh
    exact_mod_cast hh
  have hs : (p:ℝ)*U i 0 = -(q:ℝ)*((Y k r (sIdx t i) (i.val-1):ℝ)/(r.factorial:ℝ)^k) := by
    have hc' : (q:ℝ)*t.factorial = p*(r.factorial:ℝ)^k := by exact_mod_cast hc
    field_simp
    linear_combination -(U i 0:ℝ)*hc' + (q:ℝ)*he
  have hv (j : Fin k) :
      scl (p:ℤ) (unitB k r t) i j.succ = v k r j.val (sIdx t i) (i.val-1) := by
    rw [scl,updateCol_ne (Fin.succ_ne_zero _),unitB,updateCol_ne (Fin.succ_ne_zero _),raw_inner]
  rw [form,mul_sub,sub_eq_neg_add]
  congr 1
  · rw [scl,updateCol_self,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
      ←neg_mul]
    exact hs
  · rw [dot,←Fin.sum_univ_eq_sum_range,mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [hv,col]; ring

theorem form_small {k r t p q : ℕ} (hk : 1 ≤ k)
    (hc : q*t.factorial = p*r.factorial^k) (i : Fin (k+1)) :
    |form (col k q) (scl (p:ℤ) (unitB k r t) i)| ≤ q*(3*edge k r t) := by
  rw [form_value hc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases h : i.val=0
  · rw [sIdx,ite_eq_left h,h,Nat.zero_sub,abs_of_pos (version0 hk r t).1]
    exact (version0 hk r t).2.le
  · have hl : i.val-1 < k := by omega
    rw [sIdx,ite_eq_right h,abs_of_pos (version1 hl r t).1]
    exact (version1 hl r t).2.le

theorem form_bound {k r t p q : ℕ} (hk : 1 ≤ k) (hp : 0 < p)
    (hc : q*t.factorial = p*r.factorial^k) {b : Fin (k+1) → ℤ} (hb : b ≠ 0)
    {B : ℝ} (hz : ∀ j : Fin k, |(b j.succ:ℝ)| ≤ B) :
    1 ≤ |form (col k q) b| *(k.factorial*(cost r (t+1):ℝ)^k)+
     k*(q*(3*edge k r t)*(k.factorial*(B*(cost r (t+1):ℝ)^(k-1)))) := by
  have hM : (scl (p:ℤ) (unitB k r t)).det ≠ 0 := by
    rw [scl_det,unitB_det hk];simp [hp.ne']
  refine general_bound hM hb ?_ hz (form_small hk hc)
  intro i j
  rw [scl,updateCol_ne (Fin.succ_ne_zero _)]
  exact_mod_cast unitB_hgt r t i j

#print axioms form_value
#print axioms form_small
#print axioms form_bound
end
end E68.Frame
