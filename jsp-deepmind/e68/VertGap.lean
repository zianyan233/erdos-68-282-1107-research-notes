import VertTop
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1400000
variable {N b : ℕ} {u y : ℝ} {U : ℤ} {B c : Row} {f g : Ser}

/-- AE 有限型：只用到 N 阶；不允许忽略二次摩擦项。 -/
theorem gap (hb : b+1 ≤ N) (hB : B b = 0) (hl : Live b c B)
    (hf : mass N f ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (g : Ser)
    (hv : ht b (V U c B y) < 1) (ρ : ℝ) :
    |ρ| * u^b ≤ mass N (obj b f g U c B) +
     (b*mass N (f-lin u)*ht b (V U c B y) +
      mass N (rem f g y+C ρ*X^2)*ht b (re B) +
      |ρ| * (b*mass N (f-lin u)*ht b (re B))) := by
  let T := toy b u ρ (V U c B y) (re B)
  let O := obj b f g U c B
  have he := dif N O (O-T)
  rw [sub_sub_cancel] at he
  exact (top hb hu hu' hB hl hv ρ).trans
    (he.trans (add_le_add le_rfl (toy_error hB hf hu hu' g U c ρ y)))

theorem rigid (hb : b ≤ N) (hB : B b = 0) (hl : Live b c B)
    (hf : mass N f ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : 0 < margin N b f u)
    (h : (1+2*ht b (re B)) * (mass N (obj b f g U c B) +
      mass N (rem f g y)*ht b (re B)) < margin N b f u) :
    ∃ p q : ℤ, q ≠ 0 ∧ Factor b U c B p q ∧
      ∀ F G : Ser, C (q:ℝ) * obj b F G U c B =
        (C (q:ℝ)*G - C (p:ℝ)*F) * put b (re B) F := by
  have ht₀ := ht_nn b (re B)
  have hw := ht_nn b (V U c B y)
  have he := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Vbound hb hB hf hu hu' g U c y) (by positivity)) h
  have hv : (1+2*ht b (re B))*ht b (V U c B y) < 1 := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [he]
  obtain ⟨i,hi,hne,_⟩ := endpt hB hl (show ht b (V U c B y) < 1 by
    nlinarith only [hv,ht₀,hw])
  obtain ⟨p,q,hq,hr⟩ := factor (show 2*ht b (V U c B y)*ht b (re B)<1 by
    nlinarith only [hv,hw]) ⟨i,hi,hne⟩
  exact ⟨p,q,hq,hr,identity hB hr⟩

#print axioms gap
#print axioms rigid
end
end E68.Vert
