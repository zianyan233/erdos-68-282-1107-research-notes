import SlideEGF
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1300000

def Small (x : ℚ) (h : ℕ) := ∃ z : ℤ, x = z ∧ |z| ≤ h

namespace Small
variable {x y : ℚ} {h H : ℕ}

theorem zero (h : ℕ) : Small 0 h := ⟨0,by simp,by simp⟩
theorem nat (a : ℕ) : Small (a:ℚ) a := ⟨a,by simp,by simp⟩

theorem mono (hx : Small x h) (he : h ≤ H) : Small x H := by
  obtain ⟨z,hz,ht⟩ := hx
  exact ⟨z,hz,ht.trans (by exact_mod_cast he)⟩

theorem mul (hx : Small x h) (hy : Small y H) : Small (x*y) (h*H) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨z*v,by simp,?_⟩
  rw [abs_mul,Nat.cast_mul]
  exact mul_le_mul hz hv (abs_nonneg _) (by positivity)

theorem sub (hx : Small x h) (hy : Small y H) : Small (x-y) (h+H) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨z-v,by simp,?_⟩
  rw [Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add hz hv)

theorem add (hx : Small x h) (hy : Small y H) : Small (x+y) (h+H) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  refine ⟨z+v,by simp,?_⟩
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add hz hv)

theorem sigma {α : Type} {s : Finset α} {f : α → ℚ} (hf : ∀ i ∈ s, Small (f i) h) :
    Small (∑ i ∈ s, f i) (s.card*h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,Nat.succ_mul,add_comm]
    exact (ih (fun i hi => hf i (mem_insert_of_mem hi))).add (hf a (mem_insert_self _ _))

end Small

variable {K n : ℕ} {u : ℕ → ℕ}

def mass (n : ℕ) (a : Key K) := if height a = 0 then K^n else 1

theorem mass_pos (hp : 0 < K) (n : ℕ) (a : Key K) : 1 ≤ mass n a :=
  by unfold mass;split <;> simp [Nat.one_le_pow _ K hp]

theorem mass_le (hp : 0 < K) (n : ℕ) (a : Key K) : mass n a ≤ K^n :=
  by unfold mass;split <;> simp [Nat.one_le_pow _ K hp]

theorem bounded_edge (hu : Fits u K n) (hp : 0 < K) (i j : Key K) :
    ∃ l, Small ((sys u K).A i j) l ∧ mass n i * l ≤ 2*K*mass n j := by
  by_cases hi : height i = 0
  · refine ⟨0,?_,by simp⟩
    simp [sys,hi,Small]
  have hr : height (rot i) ≠ 0 := by rwa [rot_h]
  have hw : mass n i = 1 := by simp [mass,hi]
  have h1 : Small (if j=rot i then (height i:ℚ) else 0) (K*mass n j) := by
    split
    · exact (Small.nat _).mono ((hk i).trans (Nat.le_mul_of_pos_right _ (mass_pos hp n j)))
    · exact Small.zero _
  have h2 : Small (if j=root K then (height i:ℚ)*base u (rot i) else 0) (K*mass n j) := by
    split
    · next he =>
      obtain ⟨c,hc,hc'⟩ := base_int hu hr
      rw [he,hc',mass,height_root,ite_eq_left rfl]
      exact ((Small.nat _).mul (Small.nat _)).mono (Nat.mul_le_mul (hk i) hc)
    · exact Small.zero _
  exact ⟨_,h1.add h2,le_of_eq (by rw [hw];ring)⟩

#print axioms bounded_edge
end
end E68.Slide
