import ArcExpand
namespace E68.Arc
noncomputable section
set_option maxHeartbeats 1750000

def fee : ℕ → List ℕ → ℕ
  | _, [] => 1
  | r, h::l => h*r*fee (r+1) l

theorem kerBounds (P b x : ℕ) (ts : List ℕ) (hp : 0 < P)
    (ht : ∀ t ∈ ts, P ≤ t ∧ t ≤ b) (hx : x+b ≤ 3*P) :
    1/(↑(3*P:ℕ):ℝ)^ts.length ≤ kern ts x ∧
    kern ts x ≤ 1/(P:ℝ)^ts.length := by
  induction ts with
  | nil => simp [kern]
  | cons a ts ih =>
    obtain ⟨ha,hb⟩ := ht a (by simp)
    have h1 : ((3*P:ℕ):ℝ)⁻¹ ≤ ((x:ℝ)+a)⁻¹ := by
      have hj : 0 < (x:ℝ)+a := by exact_mod_cast (by omega : 0 < x+a)
      simpa [one_div] using one_div_le_one_div_of_le hj
        (show (x:ℝ)+a ≤ ((3*P:ℕ):ℝ) by exact_mod_cast (by omega : x+a≤3*P))
    have h2 : ((x:ℝ)+a)⁻¹ ≤ (P:ℝ)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (show 0 < (P:ℝ) by positivity)
        (show (P:ℝ) ≤ (x:ℝ)+a by exact_mod_cast (by omega : P ≤ x+a))
    have ih' := ih (fun t h => ht t (by simp [h]))
    rw [kern,List.length_cons,pow_succ',pow_succ',one_div,one_div,mul_inv,mul_inv]
    simp only [one_div] at ih'
    constructor
    · exact mul_le_mul h1 ih'.1 (by positivity) (by positivity)
    · exact mul_le_mul h2 ih'.2 (by exact le_trans (by positivity) ih'.1) (by positivity)

theorem bounds (P b x : ℕ) (ts l : List ℕ) (hp : 0 < P)
    (ht : ∀ t ∈ ts, P ≤ t ∧ t ≤ b) (hx : x+b+l.sum ≤ 3*P) :
    (fee ts.length l:ℝ)/(↑(3*P:ℕ):ℝ)^(ts.length+l.length) ≤ step l (kern ts) x ∧
    step l (kern ts) x ≤ (fee ts.length l:ℝ)/(P:ℝ)^(ts.length+l.length) := by
  induction l generalizing b ts with
  | nil =>
    simp only [List.sum_nil,add_zero] at hx
    simpa [step,fee] using kerBounds P b x ts hp ht hx
  | cons h l ih =>
    have hv := expand l x h P b ts []
      ((fee (ts.length+1) l:ℝ)/(↑(3*P:ℕ):ℝ)^(ts.length+1+l.length))
      ((fee (ts.length+1) l:ℝ)/(P:ℝ)^(ts.length+1+l.length))
      hp ht (by simp) (by
        intro w hw he
        simpa [hw] using ih (b+h) w he (by simp at hx;omega))
    simp only [kern,mul_one] at hv
    rw [step,shift,fee,List.length_cons,show ts.length+(l.length+1)=ts.length+1+l.length by omega]
    push_cast
    rw [show (h:ℝ)*ts.length*(fee (ts.length+1) l:ℝ)/((3:ℝ)*P)^(ts.length+1+l.length) =
      (h:ℝ)*ts.length*((fee (ts.length+1) l:ℝ)/((3:ℝ)*P)^(ts.length+1+l.length)) by ring]
    push_cast at hv
    exact ⟨hv.1,hv.2.trans_eq (by ring)⟩

#print axioms kerBounds
#print axioms bounds
end
end E68.Arc
