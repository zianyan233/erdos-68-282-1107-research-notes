import PrismFlat
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 2400000

variable {n N h r : ℕ} {A : R → Prop}
def rose (N h : ℕ) : R := (0,(-(jq N h).2,(jq N h).1),0,0,0)
theorem rose_light (N h : ℕ) : light (rose N h) ≠ 0 := by
  change eval 0 (0 + -(jq N h).2 + 0 + 0) ≠ 0
  have hz : eval 0 (flip (raw h N)) ≠ 0 := by rw [flip_zero];exact rawNZ h N
  simp only [jq,q,eval_add,eval_neg,eval_zero,eval_mul,eval_sub,eval_X,D,T,eval_C]
  ring_nf
  have hp : (N:ℚ)+(h:ℚ)+1 ≠ 0 := by positivity
  convert mul_ne_zero hp hz using 2
  ring

theorem rose_glow (hs : Stable (F₀ N h) (flat A)) (ha : Sat A)
    {x : R} (hx : flat A x) (hxj : dot (j x) (jp N h) ≠ 0) : Glow A := by
  have gj : Cut (F₀ N h) (X-T N h) (look j (jp N h)) := fun z => response (jp_mode N h) (j z)
  have f₁ : Cut (F₀ N h) 0 (look a (p N h)) := fun z => response (p_mode N h) (a z)
  have f₂ : Cut (F₀ N h) (-X) (look a (q N h)) := fun z => response (q_mode N h) (a z)
  have f₃ : Cut (F₀ N h) (-T N h) (look j (jq N h)) := fun z => response (jq_mode N h) (j z)
  have hx₁ : (0-(X-T N h)).natDegree ≠ 0 := by
    intro hd;have hc := derivative_eq_zero.mpr hd;norm_num [T] at hc
  have hx₂ : (-X-(X-T N h)).natDegree ≠ 0 := by
    intro hd;have hc := derivative_eq_zero.mpr hd;norm_num [T] at hc
  have hx₃ : (-T N h-(X-T N h)).natDegree ≠ 0 := by
    intro hd;have hc := derivative_eq_zero.mpr hd;norm_num [T] at hc
  obtain ⟨_,h₁,p₁⟩ := hs.single f₁ gj hx₁ hx hxj
  obtain ⟨_,h₂,p₂⟩ := (hs.mask f₁).single f₂ gj hx₂ h₁ p₁
  obtain ⟨z,⟨⟨⟨⟨hz,he,hu,hv⟩,hp⟩,hq⟩,hjq⟩,hjp⟩ :=
    ((hs.mask f₁).mask f₂).single f₃ gj hx₃ h₂ p₂
  have haz : a z=0 := split (independent N h) hp hq
  have h₀ : (jq N h).1 ≠ 0 := by
    change flip (raw h N) ≠ 0
    intro hh;apply rawNZ h N;rw [←flip_zero,hh,eval_zero]
  change dot (j z) (jq N h) = 0 at hjq
  change dot (j z) (jp N h) ≠ 0 at hjp
  have hj : (j z).2 ≠ 0 := by
    intro hh
    simp only [dot,hh,zero_mul,add_zero,mul_eq_zero,h₀,or_false] at hjq
    simp [dot,hh,hjq] at hjp
  have hjz : (jq N h).1 • z = (j z).2 • rose N h := by
    apply row_ext
    · rw [map_smul,map_smul,haz,show a (rose N h)=0 from rfl,smul_zero,smul_zero]
    · rw [map_smul,map_smul,show j (rose N h)=(-(jq N h).2,(jq N h).1) from rfl]
      unfold dot at hjq
      apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      · linear_combination hjq
      · ring
    · rw [map_smul,map_smul,he,show e (rose N h)=0 from rfl,smul_zero,smul_zero]
    · rw [map_smul,map_smul,hu,show u (rose N h)=0 from rfl,smul_zero,smul_zero]
    · rw [map_smul,map_smul,hv,show v (rose N h)=0 from rfl,smul_zero,smul_zero]
  have hm := hs.scale ⟨hz,he,hu,hv⟩ (jq N h).1
  rw [hjz] at hm
  exact ⟨_,ha hj hm.1,rose_light N h⟩

theorem flat_glow (hs : Stable (F n N h) A) (ha : Sat A)
    (hr : r<h) (hr' : r<N) {x : R} (hx : flat A x) (hl : low r x) (hz : x ≠ 0) :
    Glow A := by
  by_cases hj : j x=0
  · have hn : a x≠0 := fun hm => hz (row_ext hm hj hx.2.1 hx.2.2.1 hx.2.2.2)
    exact a_flat (flat_stable hs) ha hx hj (p_hit hr hl.1 hn) (q_hit hr' hl.1 hn)
  · exact rose_glow (flat_stable hs) ha hx (jp_hit hr hl.2.1 hj)

end
#print axioms flat_glow
end E68.Prism
