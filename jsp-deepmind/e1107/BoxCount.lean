import MixedSigned

/-! AJ：任意有限 A 中按方向数立方体，允许重复顶点。 -/
noncomputable section
namespace Erdos1107.Pivot
open Finset
open scoped Classical
variable {R : Type*} [CommRing R] [DecidableEq R]

def steps (D : Finset R) : ℕ → Finset (List R)
  | 0 => {[]}
  | j+1 => (D ×ˢ steps D j).image (fun p => p.1::p.2)

omit [CommRing R] [DecidableEq R] in
lemma cons_inj : Function.Injective (fun p : R × List R => p.1::p.2) := by
  rintro ⟨x,xs⟩ ⟨y,ys⟩ h
  simp at h
  exact Prod.ext h.1 h.2

omit [CommRing R] in
lemma steps_size (D : Finset R) (j : ℕ) : (steps D j).card = D.card^j := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    rw [steps,Finset.card_image_of_injective _ cons_inj, card_product, ih, pow_succ']

omit [CommRing R] in
lemma steps_length {D : Finset R} {j : ℕ} {s : List R} (h : s ∈ steps D j) :
    s.length=j := by
  induction j generalizing s with
  | zero => simp [steps] at h; simp [h]
  | succ j ih =>
    rw [steps] at h
    obtain ⟨⟨a,t⟩,ht,rfl⟩ := mem_image.mp h
    exact congrArg Nat.succ (ih (mem_product.mp ht).2)

def origins (A : Finset R) (s : List R) := A.filter (Box id (A:Set R) s)

omit [DecidableEq R] in
lemma origin_mem {A : Finset R} {s : List R} {x : R} :
    x ∈ origins A s ↔ Box id (A:Set R) s x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  induction s with
  | nil => exact h
  | cons v s ih => exact ih h.1

lemma origin_step {D A : Finset R} (hd : ∀ x∈A, ∀ y∈A, y-x∈D) (s : List R) :
    ∑ v ∈ D, (origins A (v::s)).card = (origins A s).card ^ 2 := by
  let B := origins A s
  have sub : B⊆A := filter_subset _ _
  have h : Set.MapsTo (fun p : R × R => p.2-p.1) (↑(B ×ˢ B)) (↑D) := by
    intro z hz
    exact hd _ (sub (mem_product.mp hz).1) _ (sub (mem_product.mp hz).2)
  change _ = B.card^2
  rw [pow_two,←card_product, card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro v _
  apply Finset.card_bij (fun x _=> (x,x+v))
  · intro x hx
    obtain ⟨h1,h2⟩ := (show Box id (A:Set R) s x ∧ Box id (A:Set R) s (x+v)
      from origin_mem.mp hx)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨origin_mem.mpr h1,origin_mem.mpr h2⟩,
      add_sub_cancel_left _ _⟩
  · intro x _ y _ he
    exact congrArg Prod.fst he
  · rintro ⟨x,y⟩ hxy
    obtain ⟨h1,h2⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp h1
    have e : x+v=y := by change y-x=v at h2; rw [←h2,add_sub_cancel]
    refine ⟨x, origin_mem.mpr ?_, Prod.ext rfl e⟩
    rw [Box,e]
    exact ⟨origin_mem.mp hx,origin_mem.mp hy⟩

def cubes (D A : Finset R) (j : ℕ) := ∑ s∈steps D j, (origins A s).card

theorem cube_cs {D A : Finset R} (hd : ∀ x∈A, ∀ y∈A, y-x∈D) (j : ℕ) :
    (cubes D A j)^2 ≤ D.card^j * cubes D A (j+1) := by
  have eq : cubes D A (j+1)= ∑ s∈steps D j, (origins A s).card ^ 2 := by
    unfold cubes
    rw [steps,sum_image cons_inj.injOn,sum_product,sum_comm]
    exact sum_congr rfl fun i _ => origin_step hd i
  rw [eq,←steps_size]
  simpa only [cubes,one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
    (sum_mul_sq_le_sq_mul_sq (steps D j) (fun _ => (1:ℕ)) (fun s => (origins A s).card))

theorem cube_bound {D A : Finset R} (hd : ∀ x∈A, ∀ y∈A, y-x∈D) (j : ℕ) :
    A.card^(2^j) ≤ D.card^(2^j-(j+1)) * cubes D A j := by
  induction j with
  | zero =>
    have eq : origins A [] = A := by ext; rw [origin_mem,Box];rfl
    simp [cubes,steps,eq]
  | succ j ih =>
    have base : j+1≤2^j := Nat.lt_two_pow_self
    calc
      _ = (A.card^(2^j))^2 := by rw [←pow_mul,pow_succ]
      _ ≤ _ := Nat.pow_le_pow_left ih 2
      _ = D.card^((2^j-(j+1))*2) * cubes D A j ^ 2 := by rw [mul_pow,←pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (cube_cs hd j)
      _ = _ := by
        rw [←mul_assoc,←pow_add,show (2^j-(j+1))*2+j=2^(j+1)-(j+1+1) by rw [pow_succ];omega]

#print axioms steps_size
#print axioms origin_step
#print axioms cube_cs
#print axioms cube_bound
end Erdos1107.Pivot
