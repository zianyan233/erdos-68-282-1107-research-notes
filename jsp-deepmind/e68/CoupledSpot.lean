import CoupledLayer

namespace E68.Coupled
open Finset
noncomputable section
set_option maxHeartbeats 1500000

abbrev Cell (K : ℕ) := Key K × ℕ
variable {K N p : ℕ} {P : Row (Key K)}

def val (P : Row (Key K)) (x : Cell K) := (P x.1).coeff x.2

def live (P : Row (Key K)) (N : ℕ) :=
  (univ ×ˢ range (N+1)).filter (fun x : Cell K => height x.1 ≠ 0 ∧ val P x ≠ 0)

def whenP (p : ℕ) (x : Cell K) := p * height x.1 + x.2 - pos x.1

theorem in_live {x : Cell K} : x ∈ live P N ↔
    x.2 ≤ N ∧ height x.1 ≠ 0 ∧ val P x ≠ 0 := by
  simp [live]

theorem height_bound (a : Key K) : height a ≤ K := Nat.lt_succ_iff.mp a.val.1.isLt
theorem pos_bound (a : Key K) : pos a ≤ K := Nat.lt_succ_iff.mp a.val.2.isLt

theorem when_exact {x : Cell K} (hp : N+K < p) (hx : x ∈ live P N) :
    whenP p x + pos x.1 = p * height x.1 + x.2 ∧ N < whenP p x := by
  have hh := in_live.mp hx
  have ht := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hh.2.1)
  have hb := pos_bound x.1
  unfold whenP;omega

theorem when_sep {x y : Cell K} (hp : N+K < p) (hx : x ∈ live P N) (hy : y ∈ live P N)
    (h : height x.1 < height y.1) : whenP p x < whenP p y := by
  have h1 := (when_exact hp hx).1
  have h2 := (when_exact hp hy).1
  have h3 := (in_live.mp hx).1
  have h4 := pos_bound y.1
  have h5 := Nat.mul_le_mul_left p (show height x.1 + 1 ≤ height y.1 from h)
  rw [mul_add,mul_one] at h5
  omega

theorem first_cell (hp : N+K < p) (h : (live P N).Nonempty) :
    ∃ x ∈ live P N, ∀ y ∈ live P N, y ≠ x →
      whenP p x < whenP p y ∨
        whenP p x = whenP p y ∧ height x.1 = height y.1 ∧ pos x.1 < pos y.1 := by
  obtain ⟨z,hz,hf⟩ := exists_min_image (live P N) (whenP p) h
  let f := (live P N).filter (fun y => whenP p y = whenP p z)
  have hn : f.Nonempty := ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨x,hx,hg⟩ := exists_min_image f (fun y => pos y.1) hn
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  refine ⟨x,hx',?_⟩
  intro y hy hyx
  have hl := hf y hy
  rw [←he] at hl
  rcases hl.eq_or_lt with hxy|hl
  · have hh : height x.1 = height y.1 := by
      rcases lt_trichotomy (height x.1) (height y.1) with hlt|eq|hgt
      · exact False.elim ((when_sep hp hx' hy hlt).ne hxy)
      · exact eq
      · exact False.elim ((when_sep hp hy hx' hgt).ne hxy.symm)
    refine Or.inr ⟨hxy,hh,?_⟩
    have hm := hg y (mem_filter.mpr ⟨hy,hxy.symm.trans he⟩)
    refine lt_of_le_of_ne hm ?_
    intro hpp
    apply hyx
    have ha := (when_exact hp hx').1
    have hb := (when_exact hp hy).1
    rw [hxy,hh,hpp] at ha
    exact Prod.ext (key_eq hh.symm hpp.symm) (by omega)
  · exact Or.inl hl

#print axioms when_sep
#print axioms first_cell
end
end E68.Coupled
