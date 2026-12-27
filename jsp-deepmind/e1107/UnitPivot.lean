import PivotMissing
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! AV：合数模上的单位差枢轴。 -/
namespace Erdos1107.Scalar
open Finset
open scoped Pointwise Classical
noncomputable section
variable {R : Type*} [CommRing R] [DecidableEq R]

def grow (T : Finset R) : Finset R :=
  T ∪ (T+T) ∪ (T-T) ∪ (T*T)

lemma keep {T : Finset R} : T ⊆ grow T := by
  intro x hx
  simp only [grow,mem_union]
  exact Or.inl (Or.inl (Or.inl hx))

lemma add {x y : R} {T : Finset R} (hx : x ∈ T) (hy : y ∈ T) : x+y ∈ grow T := by
  simp only [grow,mem_union]
  exact Or.inl (Or.inl (Or.inr (mem_add.mpr ⟨x,hx,y,hy,rfl⟩)))

lemma sub {x y : R} {T : Finset R} (hx : x ∈ T) (hy : y ∈ T) : x-y ∈ grow T := by
  simp only [grow,mem_union]
  exact Or.inl (Or.inr (mem_sub.mpr ⟨x,hx,y,hy,rfl⟩))

lemma mul {x y : R} {T : Finset R} (hx : x ∈ T) (hy : y ∈ T) : x*y ∈ grow T := by
  simp only [grow,mem_union]
  exact Or.inr (mem_mul.mpr ⟨x,hx,y,hy,rfl⟩)

def four (T : Finset R) := grow (grow (grow (grow T)))

variable {q : ℕ} [NeZero q]

def Ratios (T : Finset (ZMod q)) : Finset (ZMod q) :=
  univ.filter (fun t => t=0 ∨ ∃ a∈T, ∃ b∈T, ∃ c∈T, ∃ d∈T, c≠d ∧ t*(c-d) = a-b)

/-- 不用取有限域子域分类，也不需要把除法放到 grow 里。 -/
theorem square {T : Finset (ZMod q)}
    (hproper : ∃ z : ZMod q, z ≠ 0 ∧ ¬ IsUnit z)
    (hd : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → IsUnit (x-y)) :
    T.card ^ 2 ≤ (four T).card := by
  by_cases hts : T.card ≤ 1
  · rw [pow_two]
    exact (show T.card * T.card ≤ T.card by simpa only [mul_one] using Nat.mul_le_mul_left T.card hts).trans (card_le_card
      (show T ⊆ four T from fun _ hx => keep (keep (keep (keep hx)))))
  obtain ⟨x₀,hx₀,y₀,hy₀,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hts)
  obtain ⟨z,hz,hnu⟩ := hproper
  have hmiss : Ratios T ≠ univ := by
    intro h
    have hz' : z∈ Ratios T := h ▸ mem_univ z
    obtain ⟨a,ha,b,hb,c,hc,d,hd',hne',eq⟩ := (mem_filter.mp hz').2.resolve_left hz
    by_cases h0 : a=b
    · rw [h0,sub_self] at eq
      exact hz ((hd _ hc _ hd' hne').mul_left_inj.mp (eq.trans (zero_mul _).symm))
    · have hu := hd _ ha _ hb h0
      rw [←eq] at hu
      exact hnu (IsUnit.mul_iff.mp hu).1
  have hh : (Ratios T).Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  obtain ⟨t,ht,hn⟩ := Erdos1107.Pivot.step hh hmiss isUnit_one
  have ex : ∃ a∈T, ∃ b∈T, ∃ D ∈ grow T, IsUnit D ∧ t*D=a-b := by
    rcases (mem_filter.mp ht).2 with h0|⟨a,ha,b,hb,c,hc,d,hd',hne',eq⟩
    · exact ⟨x₀,hx₀,x₀,hx₀,x₀-y₀,sub hx₀ hy₀,hd x₀ hx₀ y₀ hy₀ hxy,by simp [h0]⟩
    · exact ⟨a,ha,b,hb,c-d,sub hc hd',hd c hc d hd' hne',eq⟩
  obtain ⟨a,ha,b,hb,D,hD,hdu,e⟩ := ex
  rw [pow_two]
  refine Erdos1107.Pivot.injective_card hn hdu ?_ ?_
  · intro x hx w hw y hy v hv ne eq
    exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨x,hx,w,hw,y,hy,v,hv,ne,eq⟩⟩
  · intro x hx y hy
    rw [mul_add,mul_one,mul_comm D t,e]
    exact add (keep (mul hD (keep hx))) (mul (add (sub ha hb) hD) (keep (keep hy)))

#print axioms square
end
end Erdos1107.Scalar
