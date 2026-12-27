import ArcBounds
namespace E68.Arc
noncomputable section
set_option maxHeartbeats 1500000

def short (l : List ℕ) (H : ℕ) := ∀ h ∈ l, 1 ≤ h ∧ h ≤ H
def tide (P : ℕ) (a : ℝ) (x : ℕ) : ℝ := a * kern [P,P] x

theorem cost {l : List ℕ} {H r : ℕ} (h : short l H) (hr : 1 ≤ r) :
    1 ≤ fee r l ∧ fee r l ≤ (H*(r+l.length))^l.length ∧
    l.sum ≤ l.length * H := by
  induction l generalizing r with
  | nil => simp [fee]
  | cons b l ih =>
    obtain ⟨hb,hb'⟩ := h b (by simp)
    obtain ⟨hl,hm,hn⟩ := ih (r:=r+1) (fun i hi => h _ (by simp [hi])) (by omega)
    rw [fee,List.length_cons,List.sum_cons]
    refine ⟨by exact Nat.mul_pos (Nat.mul_pos hb hr) hl,?_,?_⟩
    · rw [show r+(l.length+1)=r+1+l.length by omega,pow_succ']
      exact Nat.mul_le_mul (Nat.mul_le_mul hb' (by omega)) hm
    · rw [Nat.succ_mul];omega

theorem tide_eq (P : ℕ) (a : ℝ) (x : ℕ) :
    tide P a x = a / ((x:ℝ)+P)^2 := by
  simp [tide,kern,sq,div_eq_mul_inv]

theorem tideTop {l : List ℕ} {P H x : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hp : 0 < P) (hx : x < P) (hs : short l H)
    (hm : l.length*H ≤ P) :
    0 ≤ step l (tide P a) x ∧
    step l (tide P a) x ≤ a * ((H*(2+l.length):ℕ):ℝ)^l.length / (P:ℝ)^(2+l.length) := by
  obtain ⟨_,h2,h3⟩ := cost (r:=2) hs (by decide)
  obtain ⟨hl,hu⟩ := bounds P P x [P,P] l hp (by simp) (by omega)
  change 0 ≤ step l (fun t => a*kern [P,P] t) x ∧ _ ≤ _
  have hw : step l (tide P a) x = a * step l (kern [P,P]) x := scale _ _ _ _
  rw [scale,hw]
  constructor
  · exact mul_nonneg ha (le_trans (by positivity) hl)
  · rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    apply hu.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h2

theorem tideGap {l : List ℕ} {P H x y : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hp : 0 < P) (hx : x < y) (hy : y < P) (hs : short l H)
    (hm : l.length * H ≤ P) :
    (y-x:ℕ) * a / (↑(3*P:ℕ):ℝ)^(3+l.length) ≤
      step l (tide P a) x - step l (tide P a) y := by
  obtain ⟨h1,_,h3⟩ := cost (r:=3) hs (by decide)
  have h4 := (bounds P P x [P,P] ((y-x)::l) hp (by simp)
    (by rw [List.sum_cons];omega)).1
  simp only [List.length_cons,List.length_nil,step,dif,show x+(y-x)=y by omega] at h4
  have h5 : y-x ≤ fee 2 ((y-x)::l) := by
    rw [fee]
    nlinarith only [Nat.mul_le_mul_left ((y-x)*2) h1]
  have h6 : ((y-x:ℕ):ℝ) / (↑(3*P:ℕ):ℝ)^(3+l.length) ≤
      step l (kern [P,P]) x - step l (kern [P,P]) y :=
    le_trans (div_le_div_of_nonneg_right (show ((y-x:ℕ):ℝ) ≤ (fee 2 ((y-x)::l):ℝ)
      by exact_mod_cast h5) (by positivity)) (by
        rw [show 3+l.length=2+(l.length+1) by omega]
        exact h4)
  unfold tide
  rw [scale,scale,←mul_sub,mul_comm _ a,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h6 ha

#print axioms cost
#print axioms tideTop
#print axioms tideGap
end
end E68.Arc
