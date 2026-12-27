import PrismRow
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 2500000

def Sat (A : R → Prop) := ∀ {x : R} {b : Poly}, b≠0 → A (b • x) → A x
def Glow (A : R → Prop) := ∃ x, A x ∧ light x ≠ 0

variable {n N h r : ℕ} {A : R → Prop}
theorem twin_hit {x : R} (hl : low r x) (hb : u x ≠ 0 ∨ v x ≠ 0)
    (hr : r<h) (hr' : r<N) :
    twin (p N h) x ≠ 0 ∧ twin (q N h) x ≠ 0 := by
  rcases hb with hu|hv
  · exact ⟨fun hw => p_hit hr hl.2.2.2.1 hu (congrArg Prod.fst hw),
      fun hw => q_hit hr' hl.2.2.2.1 hu (congrArg Prod.fst hw)⟩
  · exact ⟨fun hw => p_hit hr hl.2.2.2.2 hv (congrArg Prod.snd hw),
      fun hw => q_hit hr' hl.2.2.2.2 hv (congrArg Prod.snd hw)⟩

def blue (n : ℕ) : R := ((-cb n,0),0,0,((X:Poly)^(2*n),0),0)
theorem blue_light (hn : 0<n) : light (blue n) ≠ 0 := by
  change eval 0 (-cb n + 0 + 0 + X^(2*n)) ≠ 0
  simpa [zero_pow (by omega : 2*n ≠ 0)] using cbNZ hn

theorem blue_hue (n : ℕ) : hue n (blue n) = 0 := by
  change (X:Poly)^(2*n) • (-cb n,(0:Poly)) + (X^n*ce n) • (0:V) +
    cb n • ((X:Poly)^(2*n),(0:Poly)) + cw n • (0:V) = 0
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring

theorem hue_eq_a {x y : R} (he : e x = e y) (hu : u x = u y) (hv : v x = v y)
    (hh : hue n x = hue n y) : a x=a y := by
  rw [hue_eq,hue_eq,he,hu,hv] at hh
  have hx := add_right_cancel (add_right_cancel (add_right_cancel hh))
  have hn := pow_ne_zero (2*n) (X_ne_zero : (X:Poly) ≠ 0)
  exact Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst hx))
    (mul_left_cancel₀ hn (congrArg Prod.snd hx))

theorem twin_recover {x y : R} (hp : twin (p N h) x = twin (p N h) y)
    (hq : twin (q N h) x = twin (q N h) y) :
    u x=u y ∧ v x=v y := by
  replace hp : twin (p N h) (x-y)=0 := by rw [map_sub,hp,sub_self]
  replace hq : twin (q N h) (x-y)=0 := by rw [map_sub,hq,sub_self]
  have hu := split (x:=u (x-y)) (independent N h) (congrArg Prod.fst hp) (congrArg Prod.fst hq)
  have hv := split (x:=v (x-y)) (independent N h) (congrArg Prod.snd hp) (congrArg Prod.snd hq)
  rw [map_sub] at hu hv
  exact ⟨sub_eq_zero.mp hu,sub_eq_zero.mp hv⟩

theorem blue_glow (hs : Stable (F n N h) A) (ha : Sat A) (hn : 0<n)
    {x : R} (hx : A x) (hp : twin (p N h) x ≠ 0) (hq : twin (q N h) x ≠ 0) :
    Glow A := by
  have gp := twin_duo (n:=n) (p_mode N h)
  have gq := twin_duo (n:=n) (q_mode N h)
  have f₁ := j_cut (n:=n) (jp_mode N h)
  have f₂ := j_cut (n:=n) (jq_mode N h)
  have f₃ := e_cut (n:=n) (p_mode N h)
  have f₄ := e_cut (n:=n) (q_mode N h)
  have f₅ := hue_cut (n:=n) (p_mode N h)
  have f₆ := hue_cut (n:=n) (q_mode N h)
  obtain ⟨x₁,h₁,p₁,q₁⟩ := hs.dual (look j (jp N h)) gp gq hx hp hq
  have s₁ := hs.mask f₁
  obtain ⟨x₂,h₂,p₂,q₂⟩ := s₁.dual (look j (jq N h)) gp gq h₁ p₁ q₁
  have s₂ := s₁.mask f₂
  obtain ⟨x₃,h₃,p₃,q₃⟩ := s₂.dual (look e (p N h)) gp gq h₂ p₂ q₂
  have s₃ := s₂.mask f₃
  obtain ⟨x₄,h₄,p₄,q₄⟩ := s₃.dual (look e (q N h)) gp gq h₃ p₃ q₃
  have s₄ := s₃.mask f₄
  obtain ⟨x₅,h₅,p₅,q₅⟩ := s₄.dual (look (hue n) (p N h)) gp gq h₄ p₄ q₄
  have s₅ := s₄.mask f₅
  obtain ⟨x₆,h₆,p₆,q₆⟩ := s₅.dual (look (hue n) (q N h)) gp gq h₅ p₅ q₅
  have s₆ := s₅.mask f₆
  have hd : (2*((0-2*c n)-(-X-2*c n))).natDegree ≠ 0 := by
    rw [show 2*((0-2*c n)-(-X-2*c n))=X+X by ring]
    intro hd
    have hc := derivative_eq_zero.mpr hd
    norm_num at hc
  obtain ⟨z,⟨⟨⟨⟨⟨⟨hz,z₁⟩,z₂⟩,z₃⟩,z₄⟩,z₅⟩,z₆⟩,d,hne,zp,zq⟩ :=
    s₆.both gp gq hd h₆ p₆ q₆ (twin (p N h) (blue n)) (twin (q N h) (blue n))
  rw [←map_smul] at zp zq
  obtain ⟨hu,hv⟩ := twin_recover zp zq
  have hj : j z = j (d • blue n) := by
    rw [map_smul,show j (blue n)=0 from rfl,smul_zero]
    exact split (j_independent N h) z₁ z₂
  have he : e z = e (d • blue n) := by
    rw [map_smul,show e (blue n)=0 from rfl,smul_zero]
    exact split (independent N h) z₃ z₄
  have hh : hue n z = hue n (d • blue n) := by
    rw [map_smul,blue_hue,smul_zero]
    exact split (independent N h) z₅ z₆
  have heq := row_ext (hue_eq_a he hu hv hh) hj he hu hv
  exact ⟨_,ha hne (heq ▸ hz),blue_light hn⟩

end
#print axioms blue_glow
end E68.Prism
