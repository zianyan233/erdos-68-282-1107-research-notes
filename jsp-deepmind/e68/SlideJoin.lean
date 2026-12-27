import SlideAim
import SlideExtract
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1600000

structure Allow (K n r H J L : ℕ) : Prop where
  layers : 0 < K
  box : room K n r L H
  start : cost r (dim K - 1) < L
  span : dim K + (cost r (dim K) - L) ≤ J+1
  wave : 2*J ≤ L
  late : 8*K ≤ L

variable {K n r H J L : ℕ} {u : ℕ → ℕ}

theorem net (hu : Fits u K n) (ha : Allow K n r H J L)
    {y : Key K → ℝ} (hy : ∀ a, Reads (cutG u a) (y a)) :
    Network y (U K n r H J) (V K n r H J L) := by
  obtain ⟨c,hc,hz,ht⟩ := many hu ha.layers ha.box ha.start
  intro v hv
  have hv' : (fun i => (v i:ℚ)) ≠ 0 := fun e => hv
    (funext fun i => by simpa using congrFun e i)
  obtain ⟨s,hs,he⟩ := ht _ hv'
  have hs' : s ≤ J := Nat.le_of_lt_succ (hs.trans_le ha.span)
  have h (i : Key K) := column hu ha.layers hc hs' i
  unfold Small at h
  choose w hw hsize using h
  refine ⟨w,⟨fun i => by exact_mod_cast hsize i,aim hu ha.layers hc hz hs' ha.wave ha.late hy hw⟩,?_⟩
  intro hb
  have h1 : (∑ i, (w i:ℚ)*v i) = 0 := by exact_mod_cast hb
  simp only [←hw,mul_assoc,←mul_sum] at h1
  exact he ((mul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.factorial_ne_zero _))

theorem offset {ι : Type} [Fintype ι] {a : ι} {x : ι → ℝ} (h1 : x a = 1)
    {z : ι → ℤ} (hz : z a = 0) {b : ι → ℤ} (hb : b ≠ 0) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, i ≠ a → c i = b i) ∧
      Pair (fun i => x i - z i) c = Pair x b := by
  classical
  let t := ∑ i, b i*z i
  let c := fun i => b i + if i=a then t else 0
  have hc (i : ι) (hi : i ≠ a) : c i = b i := by simp [c,hi]
  refine ⟨c,?_,hc,?_⟩
  · intro e
    have ht : t=0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : i=a
      · rw [hi,hz,mul_zero]
      · rw [←hc i hi,e];simp
    exact hb (by simpa [c,ht] using e)
  · simp only [Pair,c,Int.cast_add,add_mul,sum_add_distrib]
    have hh : (∑ i, (↑(if i=a then t else 0:ℤ):ℝ)*(x i-z i)) = t := by
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp [hz,h1]
      · intro i _ hi;simp [hi]
    rw [hh]
    simp only [mul_sub,sum_sub_distrib,t,Int.cast_sum,Int.cast_mul]
    ring

#print axioms net
#print axioms offset
end
end E68.Slide
