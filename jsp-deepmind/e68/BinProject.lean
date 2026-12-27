import BinTaylor

namespace E68.Bins
open Finset
noncomputable section
set_option maxHeartbeats 1050000

def lift {T : ℕ} (D : ℕ) (a : Fin (T+1) → ℤ) (j : Fin (T+1)) :=
  a j * (D:ℤ)^(T-j.val)

def bins (D : ℕ) (b : ℕ → ℕ) (t : ℕ) : ℝ := (b t:ℝ)/(D:ℝ)^t

def coeff {T : ℕ} (a : Fin (T+1) → ℤ) (b : ℕ → ℕ) (t : ℕ) : ℤ :=
  ∑ j, a j * (if j.val ≤ t then (b (t-j.val):ℤ) else 0)

theorem scaled {T D L : ℕ} (hD : 1 ≤ D) (a : Fin (T+1) → ℤ) (b : ℕ → ℕ)
    (t : ℕ) (ht : t ≤ L) :
    (D:ℝ)^t * conv (lift D a) (bins D b) L t = (D:ℝ)^T * (coeff a b t:ℝ) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  simp only [conv,coeff,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val ≤ t
  · rw [ite_eq_left ⟨h,by omega⟩,ite_eq_left h,bins,lift]
    push_cast
    field_simp
    have he : (D:ℝ)^t*D^(T-j.val) = (D:ℝ)^(t-j.val)*D^T := by
      rw [← pow_add,← pow_add,show t+(T-j.val)=t-j.val+T by omega]
    linarith only [congrArg (fun x : ℝ => (a j:ℝ)*b (t-j.val)*x) he]
  · rw [ite_eq_right (by tauto : ¬(j.val ≤ t ∧ t-j.val ≤ L)),ite_eq_right h]
    simp

theorem low {T D L : ℕ} (hD : 1 ≤ D) (hL : T ≤ L)
    (a : Fin (T+1) → ℤ) (b : ℕ → ℕ) (t : ℕ) (ht : t ≤ T) :
    conv (lift D a) (bins D b) L t = (↑((D:ℤ)^(T-t)*coeff a b t):ℝ) := by
  apply mul_left_cancel₀ (by positivity : (D:ℝ)^t ≠ 0)
  rw [scaled hD a b t (ht.trans hL)]
  push_cast
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ht]

theorem high {T D L : ℕ} (hD : 1 ≤ D) (a : Fin (T+1) → ℤ)
    (b : ℕ → ℕ) (i : Fin T) (hL : 2*T ≤ L) :
    (D:ℝ)^(i.val+1)*conv (lift D a) (bins D b) L (T+(i.val+1)) =
      (↑(∑ j, a j * panel T b i j):ℝ) := by
  have he : coeff a b (T+(i.val+1)) = ∑ j, a j * panel T b i j := by
    apply sum_congr rfl
    intro j _
    rw [ite_eq_left (by omega)]
    rfl
  apply mul_left_cancel₀ (by positivity : (D:ℝ)^T ≠ 0)
  rw [← mul_assoc,← pow_add,scaled hD a b _ (by omega : T+(i.val+1) ≤ L),he]

def lowSum {T : ℕ} (D : ℕ) (a : Fin (T+1) → ℤ) (b : ℕ → ℕ) (h : ℕ) : ℤ :=
  ∑ t ∈ range (T+1), (t.choose h:ℤ)*((D:ℤ)^(T-t)*coeff a b t)

def spill {T : ℕ} (D L : ℕ) (a : Fin (T+1) → ℤ) (b : ℕ → ℕ) (h : ℕ) : ℝ :=
  ∑ i ∈ range L, ((T+1+i).choose h:ℝ)*conv (lift D a) (bins D b) L (T+1+i)

def err {T : ℕ} (D L : ℕ) (a : Fin (T+1) → ℤ) (b : ℕ → ℕ) (h : ℕ) (R : ℝ) :=
  spill D L a b h + (moment (lift D a) h:ℝ)*(R - ∑ t ∈ range (L+1), bins D b t)

theorem affine {T D L h : ℕ} {a : Fin (T+1) → ℤ} (hD : 1 ≤ D) (hL : T ≤ L)
    (b : ℕ → ℕ) (hf : First (lift D a) h) (R : ℝ) :
    (moment (lift D a) h:ℝ)*R = ↑(lowSum D a b h) + err D L a b h R := by
  have hw := weighted (L:=L) hf (bins D b)
  rw [show T+L+1=T+1+L by omega,sum_range_add] at hw
  have hz : (∑ t ∈ range (T+1), (t.choose h:ℝ)*conv (lift D a) (bins D b) L t) =
      ↑(lowSum D a b h) := by
    unfold lowSum
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro t ht
    rw [low hD hL a b t (Nat.le_of_lt_succ (mem_range.mp ht))]
    push_cast; rfl
  rw [hz] at hw
  unfold err spill
  linarith only [hw]

end
#print axioms scaled
#print axioms high
#print axioms affine
end E68.Bins
