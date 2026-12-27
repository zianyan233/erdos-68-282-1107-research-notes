import FrontTriple

namespace E68.Front
noncomputable section
set_option maxHeartbeats 1400000

theorem fees {s t : ℕ} {y z E : ℝ}
    (hs : 8 ≤ s) (ht : 1000 ≤ t)
    (hy : 1 ≤ y) (hyy : y ≤ H s t) (hz : |z| ≤ H s t)
    (he : 0 ≤ E) (he' : (H s t:ℝ)^64 * E ≤ 1) :
    2*(H s t:ℝ)*E < y ∧
    (↑((s:ℤ)^(4*t/5)):ℝ) * (4*(H s t:ℝ)^3*E*(|z|+|y|)) ≤
      (↑((s:ℤ)^(t/4+1)):ℝ) * y^2 := by
  let K := (H s t:ℝ)
  have hk : 8 ≤ K := by dsimp only [K];exact_mod_cast h8 hs t
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 < K := by linarith
  have hks : K = (s:ℝ)^(t/100+1) := by simp [K,H]
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hE : K^64 * E ≤ 1 := he'
  have hsmall : 8*K*E ≤ 1 := by
    refine le_trans ?_ hE
    apply mul_le_mul_of_nonneg_right _ he
    calc
      _ ≤ K*K := by gcongr
      _ = K^2 := by ring
      _ ≤ _ := by exact pow_le_pow_right₀ hk1 (by decide)
  constructor
  · change 2*K*E < y
    linarith
  · have hz1 : |z|+|y| ≤ K + K := add_le_add hz (by rw [abs_of_pos (by linarith : 0<y)];exact hyy)
    have hd : (s:ℝ)^(4*t/5) ≤ K^80 := by
      rw [hks,←pow_mul]; exact pow_le_pow_right₀ hs1 (by omega)
    have hc : K^21 ≤ (s:ℝ)^(t/4+1) := by
      rw [hks,←pow_mul]; exact pow_le_pow_right₀ hs1 (by omega)
    push_cast
    change (s:ℝ)^(4*t/5) * (4*K^3*E*(|z|+|y|)) ≤ _
    calc
      _ ≤ K^80 * (4*K^3*E*(K+K)) := by gcongr
      _ = 8*K^20*(K^64*E) := by ring
      _ ≤ K*K^20*1 := by gcongr
      _ = K^21 := by ring
      _ ≤ (s:ℝ)^(t/4+1) := hc
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy)

def short (s t : ℕ) (x y z : ℝ) (a b c : ℤ) :=
  |a| ≤ H s t ∧ |b| ≤ H s t ∧ |c| ≤ H s t ∧
    (H s t:ℝ)^64 * |dot a b c x y z| ≤ 1

def proportional (a b c d e f : ℤ) :=
  b*f-c*e = 0 ∧ c*d-a*f = 0 ∧ a*e-b*d = 0

theorem triple {h : ℕ} (hh : 0 < h) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ t g : ℕ, 300*h^2 ≤ t → 1000 ≤ t → 300*h*g ≤ t →
      ∀ X : ℝ,
      let x := point X (s-h) (t+g)
      let y := point X s t
      let z := point X (s+h) (t-g)
      1 ≤ y → y ≤ H s t → |z| ≤ H s t →
      ∀ a b c d e f : ℤ, short s t x y z a b c → short s t x y z d e f →
        proportional a b c d e f := by
  obtain ⟨n,hn⟩ := uv_sep hh
  refine ⟨max (max 8 h) n,?_⟩
  intro s hs t g ht ht1 hg X x y z hy hyy hz a b c d e f hA hF
  have hh' : h ≤ s := by omega
  have hs8 : 8 ≤ s := by omega
  have hgt : g ≤ t := by nlinarith [Nat.mul_le_mul_right g hh]
  have heq : x*z*(v s h:ℝ)^t = (↑((u s h * v s h)^g:ℤ):ℝ)*(u s h:ℝ)^t*y^2 :=
    cross X hh' hgt
  obtain ⟨ha,hb,hc,hA⟩ := hA
  obtain ⟨hd,hee,hf,hF⟩ := hF
  let E := max |dot a b c x y z| |dot d e f x y z|
  have hE : (H s t:ℝ)^64 * E ≤ 1 := by
    dsimp only [E]
    rcases le_total |dot a b c x y z| |dot d e f x y z| with he|he
    · rw [max_eq_right he];exact hF
    · rw [max_eq_left he];exact hA
  have he : 0 ≤ E := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨he1,he2⟩ := fees hs8 ht1 hy hyy hz he hE
  obtain ⟨hu,hv⟩ := uv_pos hh'
  exact rank (hn s (by omega) t ht) (by positivity) (by positivity)
    (by linarith) heq (cost hs8 hh' ht1 hg) he1 he2 ha hb hc hd hee hf
      (le_max_left _ _) (le_max_right _ _)

end
#print axioms fees
#print axioms triple
end E68.Front
