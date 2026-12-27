import FrameShear
import Mathlib.Data.Fintype.EquivFin
namespace E68.Slide
open Finset Matrix
noncomputable section
set_option maxHeartbeats 1300000

variable {ι : Type} [Fintype ι]

def Pair (x : ι → ℝ) (b : ι → ℤ) := ∑ i, (b i:ℝ)*x i
def ShortRow (x : ι → ℝ) (U V : ℝ) (w : ι → ℤ) :=
  (∀ i, |(w i:ℝ)| ≤ U) ∧ |Pair x w| ≤ V
def Network (x : ι → ℝ) (U V : ℝ) :=
  ∀ v : ι → ℤ, v ≠ 0 → ∃ w, ShortRow x U V w ∧ (∑ i, w i * v i) ≠ 0

variable {x : ι → ℝ} {U V : ℝ}

theorem Network.pull (h : Network x U V) {α : Type} [Fintype α] (e : α ≃ ι) :
    Network (x ∘ e) U V := by
  intro v hv
  have he : v ∘ e.symm ≠ 0 := by
    intro hz
    exact hv (funext fun i => by simpa using congrFun hz (e i))
  obtain ⟨w,⟨hw,hs⟩,h0⟩ := h _ he
  refine ⟨w ∘ e,⟨fun i => hw _,?_⟩,?_⟩
  · change |∑ i, (w (e i):ℝ)*x (e i)| ≤ V
    rwa [Equiv.sum_comp e (fun j => (w j:ℝ)*x j)]
  · rw [←Equiv.sum_comp e] at h0
    simpa using h0

theorem Network.obtain [DecidableEq ι] (h : Network x U V) (s : Finset ι) :
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧ ∀ i ∈ s, ShortRow x U V (M i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨M,hM,hs⟩ := ih
    let v := M.transpose.adjugate a
    have he (w : ι → ℤ) : (M.updateRow a w).det = ∑ i, w i*v i := by
      rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec,mulVec,dotProduct]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    have hv : v ≠ 0 := by
      intro hv
      have ht := he (M a)
      rw [updateRow_eq_self] at ht
      exact hM (by simpa [hv] using ht)
    obtain ⟨w,hw,hn⟩ := h v hv
    refine ⟨M.updateRow a w,by rwa [he],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [updateRow_self];exact hw
    · rw [updateRow_ne (by rintro rfl;contradiction : i≠a)]
      exact hs i hi

theorem Network.shear {k : ℕ} (h : Network x U V) (e : Fin (k+1) ≃ ι)
    (he : x (e 0) = 1) {b : ι → ℤ} (hb : b ≠ 0) {B : ℝ}
    (hh : ∀ i, i ≠ e 0 → |(b i:ℝ)| ≤ B) :
    1 ≤ |Pair x b| *(k.factorial*U^k)+k*(V*(k.factorial*(B*U^(k-1)))) := by
  obtain ⟨M,hM,hm⟩ := (h.pull e).obtain univ
  have hf (v : Fin (k+1) → ℤ) :
      Frame.form (fun j => x (e j.succ)) v = Pair (x ∘ e) v := by
    rw [Frame.form,Pair,Fin.sum_univ_succ]
    simp only [Function.comp_apply,he,mul_one]
    exact congrArg (_+·) (sum_congr rfl (fun _ _ => mul_comm _ _))
  have h1 : b ∘ e ≠ 0 := by
    intro h0
    exact hb (funext fun j => by simpa using congrFun h0 (e.symm j))
  have h2 : Frame.form (fun j => x (e j.succ)) (b ∘ e) = Pair x b := by
    rw [hf]
    exact Equiv.sum_comp e (fun j => (b j:ℝ)*x j)
  rw [←h2]
  refine Frame.general_bound hM h1 (fun i j => (hm i (mem_univ _)).1 _)
    (fun j => hh _ (e.injective.ne (Fin.succ_ne_zero j))) ?_
  intro i
  rw [hf]
  exact (hm i (mem_univ _)).2

#print axioms Network.obtain
#print axioms Network.shear
end
end E68.Slide
