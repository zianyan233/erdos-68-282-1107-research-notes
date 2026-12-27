import PrismRow
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {r s t : ℕ} {x y : V}
theorem cap.add (hx : cap r x) (hy : cap r y) : cap r (x+y) := by
  exact ⟨(natDegree_add_le _ _).trans (max_le hx.1 hy.1),
    (natDegree_add_le _ _).trans (max_le hx.2 hy.2)⟩
theorem cap.sub (hx : cap r x) (hy : cap r y) : cap r (x-y) := by
  exact ⟨(natDegree_sub_le _ _).trans (max_le hx.1 hy.1),
    (natDegree_sub_le _ _).trans (max_le hx.2 hy.2)⟩
theorem cap.smul (hx : cap r x) {b : Poly} (hb : b.natDegree ≤ s) (ht : s+r ≤ t) :
    cap t (b • x) := by
  simp only [cap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨natDegree_mul_le.trans ((Nat.add_le_add hb hx.1).trans ht),
    natDegree_mul_le.trans ((Nat.add_le_add hb hx.2).trans ht)⟩
theorem cap.det_le (hx : cap r x) (hy : cap s y) : (det x y).natDegree ≤ r+s := by
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hx.1 hy.2))
    (natDegree_mul_le.trans (Nat.add_le_add hx.2 hy.1)))
theorem cap.rise_le (hx : cap r x) {l b : Poly} (hl : l.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) : cap (r+1) (rise l b x) := by
  have he : 1+r ≤ r+1 := by omega
  have ha := Nat.le_succ r
  exact ⟨(natDegree_add_le _ _).trans (max_le ((Ddeg _).trans (hx.1.trans ha))
      (natDegree_mul_le.trans ((Nat.add_le_add hl hx.2).trans he))),
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((Ddeg _).trans (hx.2.trans ha)) (hx.1.trans ha)))
      (natDegree_mul_le.trans ((Nat.add_le_add hb hx.2).trans he)))⟩

theorem Ldeg (h : ℕ) : (L h).natDegree ≤ 1 := by
  apply natDegree_mul_le.trans;simp
theorem coeff_deg (n : ℕ) :
    (2*c n).natDegree ≤ 1 ∧ (c n).natDegree ≤ 1 ∧ (X-c n).natDegree ≤ 1 ∧
    (2*c n+1).natDegree ≤ 1 ∧ (2*(X:Poly)).natDegree ≤ 1 := by
  have hx : (2*c n).natDegree ≤ 1 := by rw [two_mul];apply (natDegree_add_le _ _).trans;simp [c]
  refine ⟨hx,by simp [c],(natDegree_sub_le _ _).trans (by simp [c]),
    (natDegree_add_le _ _).trans (max_le hx (by simp)),?_⟩
  rw [two_mul];apply (natDegree_add_le _ _).trans;simp

theorem low.step {x : R} (hx : low r x) (n N h : ℕ) :
    low (r+1) (F n N h x) := by
  have ht : (T N h-X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by rw [T,natDegree_C,natDegree_X];decide)
  have hs : (X-T N h).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by rw [T,natDegree_C,natDegree_X];decide)
  have hr : 1+r ≤ r+1 := by omega
  rcases hx with ⟨ha,hj,he,hu,hv⟩
  obtain ⟨h₂,h₁,h₃,h₄,h₅⟩ := coeff_deg n
  exact ⟨((ha.rise_le (Ldeg h) ht).add (he.smul h₁ hr)).add (hu.smul h₂ hr),
    hj.rise_le (Ldeg (h+1)) hs,(he.rise_le (Ldeg h) ht).add (he.smul h₃ hr),
    ((hu.rise_le (Ldeg h) ht).sub (hu.smul h₂ hr)).add (hv.smul h₅ hr),
    ((hv.rise_le (Ldeg h) ht).sub (hv.smul h₄ hr)).add (hu.smul h₅ hr)⟩

theorem low.scale {x : R} (hx : low r x) {b : Poly} (hb : b.natDegree ≤ s)
    (ht : s+r ≤ t) : low t (b • x) := by
  simp only [low,map_smul]
  exact ⟨hx.1.smul hb ht,hx.2.1.smul hb ht,hx.2.2.1.smul hb ht,
    hx.2.2.2.1.smul hb ht,hx.2.2.2.2.smul hb ht⟩

theorem low.combo {x y z : R} (l₁ : low r x) (l₂ : low r y) (l₃ : low r z) :
    low r (x-y+z) := by
  simp only [low,map_add,map_sub]
  exact ⟨(l₁.1.sub l₂.1).add l₃.1,(l₁.2.1.sub l₂.2.1).add l₃.2.1,
    (l₁.2.2.1.sub l₂.2.2.1).add l₃.2.2.1,(l₁.2.2.2.1.sub l₂.2.2.2.1).add l₃.2.2.2.1,
    (l₁.2.2.2.2.sub l₂.2.2.2.2).add l₃.2.2.2.2⟩

theorem low.tri_le {x : R} (hx : low r x) (n N h : ℕ) :
    low (3*r+3) (tri (F n N h) e x) := by
  have hy := hx.step n N h
  have hz := hy.step n N h
  have l₁ := hz.scale (t:=3*r+3) (hx.2.2.1.det_le hy.2.2.1) (by omega)
  have l₂ := hy.scale (t:=3*r+3) (hx.2.2.1.det_le hz.2.2.1) (by omega)
  have l₃ := hx.scale (t:=3*r+3) (hy.2.2.1.det_le hz.2.2.1) (by omega)
  exact low.combo l₁ l₂ l₃

end
#print axioms low.tri_le
end E68.Prism
