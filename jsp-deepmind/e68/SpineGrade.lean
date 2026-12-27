import SpineTrace
namespace E68.Spine
open Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {F I : Type} [Field F] [CharZero F]
variable {W : Submodule F (I → F)} {d : I → ℕ}
def count (d : I → ℕ) (v : I → F) (i : I) := (d i : F) * v i
def crop (s : Finset ℕ) (v : I → F) (d : I → ℕ) (i : I) :=
  if d i ∈ s then (0:F) else v i

theorem separate (h : ∀ v ∈ W, count d v ∈ W) {v : I → F} (hv : v∈W)
    (j : ℕ) (s : Finset ℕ) (hj : j∉s) :
    ∃ w ∈ W, (∀ i, d i=j → w i=v i) ∧ ∀ i, d i∈s → w i=0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,fun _ _ => rfl,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w,hw,hj',hs⟩ := ih (fun h' => hj (mem_insert_of_mem h'))
    have hn : (j:F)-a≠0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show j≠a by intro he;exact hj (mem_insert.mpr (Or.inl he)))
    refine ⟨_,W.smul_mem ((j:F)-a)⁻¹ (W.sub_mem (h _ hw) (W.smul_mem (a:F) hw)),?_,?_⟩
    · intro i hi
      simp only [Pi.smul_apply,Pi.sub_apply,count,smul_eq_mul,hi,hj' i hi,←sub_mul,
        inv_mul_cancel_left₀ hn]
    · intro i hi
      simp only [Pi.smul_apply,Pi.sub_apply,count,smul_eq_mul]
      rcases mem_insert.mp hi with he|he
      · rw [he,sub_self,mul_zero]
      · simp [hs _ he]

theorem grade [Fintype I] (h : ∀ v ∈ W, count d v ∈ W) {v : I → F} (hv : v∈W)
    (j : ℕ) : (fun i => if d i=j then v i else 0) ∈ W := by
  obtain ⟨w,hw,hj,hs⟩ := separate h hv j ((univ.image d).erase j) (notMem_erase _ _)
  convert hw using 1
  funext i
  split
  · exact (hj i (by assumption)).symm
  · exact (hs i (mem_erase.mpr ⟨by assumption,mem_image_of_mem d (mem_univ _)⟩)).symm

theorem torus [Fintype I] (h : ∀ v ∈ W, count d v ∈ W) {v : I → F} (hv : v∈W)
    (s : F) : (fun i => s^(d i)*v i) ∈ W := by
  have hm := W.sum_mem (t:=univ.image d) (fun j _ => W.smul_mem (s^j) (grade h hv j))
  convert hm using 1
  funext i
  rw [Finset.sum_apply,sum_eq_single_of_mem (d i) (mem_image_of_mem d (mem_univ _))]
  · simp
  · intro j _ hj;simp [Ne.symm hj]

end
#print axioms separate
#print axioms grade
#print axioms torus
end E68.Spine
