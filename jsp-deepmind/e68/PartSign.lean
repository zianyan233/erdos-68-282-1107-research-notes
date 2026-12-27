import PartBound

namespace E68.Part
open Finset
noncomputable section
set_option maxHeartbeats 950000

theorem tri_mono : StrictMono tri :=
  strictMono_nat_of_lt_succ (fun k => by rw [tri_succ];omega)

theorem shortest {n k h : ℕ} {I : Finset ℕ} (hi : Obj n k h I) : tri k ≤ n := by
  induction k generalizing n h I with
  | zero => simp [tri,total]
  | succ k ih =>
    have hI : I.Nonempty := card_pos.mp (by rw [hi.1];omega)
    let r := I.max' hI
    have hr : r ∈ I := I.max'_mem _
    have hl : k+2 ≤ r := (up_bound hi (fun t ht => I.le_max' t ht)).resolve_right (by omega)
    have ht : r+total (I.erase r) = n := by
      rw [← hi.2.1];exact add_sum_erase I (fun t => t) hr
    have hp : Obj (total (I.erase r)) k 1 (I.erase r) :=
      ⟨by rw [card_erase_of_mem hr,hi.1];omega,rfl,
       fun t ht => hi.2.2.1 _ (mem_of_mem_erase ht),fun t h2 h1 => by omega⟩
    have hs := ih hp
    rw [tri_succ];omega

theorem empty_above {n k : ℕ} (hn : n < tri k) : A n k = 0 := by
  unfold A weight;apply sum_eq_zero
  intro I hi
  exact False.elim (not_le.mpr hn (shortest (member.mp hi)))

theorem Apos {n k : ℕ} (hk : 1 ≤ k) (hn : tri k ≤ n) : 0 < A n k := by
  rcases k with _|t
  · omega
  let r := t+2+(n-tri (t+1))
  have hr : t+2 ≤ r := Nat.le_add_right _ _
  have hh : r ∉ Icc 2 (t+1) := by simp;omega
  have hi : Obj n (t+1) 1 (insert r (Icc 2 (t+1))) := by
    refine ⟨by rw [card_insert_of_notMem hh,sum_card],?_,?_,fun x hx hl => by omega⟩
    · rw [total,sum_insert hh]
      change r + tri t = n
      unfold r;rw [tri_succ] at *;omega
    · intro x hx
      rcases mem_insert.mp hx with he|he
      · omega
      · exact (mem_Icc.mp he).1
  exact sum_pos (fun _ _ => wpos _) ⟨_,member.mpr hi⟩

def top (p q : ℚ) (n k : ℕ) := (p+q*k)*A n k
def coef (p q : ℚ) (n k : ℕ) := ∑ j ∈ range (k+1),(-1:ℚ)^j*top p q n j

theorem rec_coef (p q : ℚ) (n k : ℕ) :
    (-1:ℚ)^(k+1)*coef p q n (k+1) = top p q n (k+1) - (-1:ℚ)^k*coef p q n k := by
  rw [coef,coef,sum_range_succ _ (k+1),mul_add,← mul_assoc,← mul_pow]
  norm_num
  rw [pow_succ];ring

theorem sign_bounds {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {n k : ℕ} (hn : tri k ≤ n) :
    top p q n k / 7 ≤ (-1:ℚ)^k*coef p q n k ∧
    (-1:ℚ)^k*coef p q n k ≤ top p q n k := by
  induction k with
  | zero =>
    have ha : 0 ≤ A n 0 := weight_nn n _ 1
    simp [coef,top];linarith [mul_nonneg hp ha]
  | succ k ih =>
    have hk : tri k ≤ n := (tri_mono.monotone (Nat.le_succ k)).trans hn
    obtain ⟨h1,h2⟩ := ih hk
    have ha : 0 ≤ A n k := weight_nn n _ 1
    have hb : 0 ≤ A n (k+1) := weight_nn n _ 1
    have ht : 0 ≤ top p q n k := by unfold top; positivity
    have hl : top p q n k ≤ 6/7 * top p q n (k+1) := by
      have hx := mul_le_mul_of_nonneg_left (compare_all hn)
        (by positivity : 0 ≤ p+q*(k:ℚ))
      unfold top;push_cast;linarith [mul_nonneg hq.le hb]
    rw [rec_coef]
    constructor <;> linarith

theorem sign_strict {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q)
    {n k : ℕ} (hk : 1 ≤ k) (hn : tri k ≤ n) : 0 < (-1:ℚ)^k*coef p q n k := by
  apply lt_of_lt_of_le _ (sign_bounds hp hq hn).1
  have ha := Apos hk hn
  have hh : 0 < k := hk
  unfold top;positivity

end
#print axioms shortest
#print axioms Apos
#print axioms sign_bounds
#print axioms sign_strict
end E68.Part
