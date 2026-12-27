import RootComm
import Mathlib.GroupTheory.Index

/-! 多重交中某个指数二子群的像的阶。源 A 为有限阿贝尔群。 -/
namespace Erdos1107.RootComm
variable {A : Type*} [CommGroup A] [Finite A]

def torsion (A : Type*) [CommGroup A] (n : ℕ) : Subgroup A :=
  (powMonoidHom n : A →* A).ker

omit [Finite A] in
lemma mem {n : ℕ} {a : A} : a ∈ torsion A n ↔ a^n=1 := Iff.rfl

lemma mono {H : Type*} [Group H] [Finite H] {B C : Subgroup H} (h : B≤C) :
    Nat.card B ≤ Nat.card C :=
  Nat.card_le_card_of_injective (fun x => (⟨x.val,h x.property⟩:C))
    (fun _ _ he => Subtype.ext (congrArg (fun z : C => z.val) he))

lemma doubling (A : Type*) [CommGroup A] [Finite A] (n : ℕ) :
    Nat.card (torsion A (2*n)) ≤ Nat.card (torsion A 2)*Nat.card (torsion A n) := by
  let S := torsion A (2*n)
  let φ : S →* A := (powMonoidHom 2).comp S.subtype
  have hk : Nat.card φ.ker ≤ Nat.card (torsion A 2) := by
    apply Nat.card_le_card_of_injective
      (fun x : φ.ker => (⟨x.val.val,x.property⟩:torsion A 2))
    exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : torsion A 2 => z.val) he))
  have hr : φ.range ≤ torsion A n := by
    rintro _ ⟨x,rfl⟩
    change (x.val^2)^n=1
    rw [←pow_mul]
    exact x.property
  exact (Subgroup.card_ker_mul_card_range φ).symm.le.trans (Nat.mul_le_mul hk (mono hr))

lemma bound (A : Type*) [CommGroup A] [Finite A] (n : ℕ) :
    Nat.card (torsion A (2^n)) ≤ (Nat.card (torsion A 2))^n := by
  induction n with
  | zero =>
    have h : torsion A 1=⊥ := by ext; simp [mem]
    simp [h]
  | succ n ih =>
    rw [Nat.pow_succ',Nat.pow_succ']
    exact (doubling _ _).trans (Nat.mul_le_mul_left _ ih)

theorem image_bound {D : Type*} [Group D] (φ : A →* D) (n : ℕ)
    (h : ∀ x : A, φ x^(2^n)=1) :
    Nat.card φ.range ≤ (Nat.card (torsion A 2))^n := by
  let f : A →* A := powMonoidHom (2^n)
  have hf : f.range ≤ φ.ker := by
    rintro _ ⟨x,rfl⟩
    change φ (x^(2^n))=1
    rw [map_pow,h]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=φ.ker))
  calc
    _ = Nat.card A := Subgroup.card_ker_mul_card_range φ
    _ = Nat.card f.range*Nat.card (torsion A (2^n)) :=
      (Subgroup.card_ker_mul_card_range f).symm.trans (Nat.mul_comm ..)
    _ ≤ _ := Nat.mul_le_mul (mono hf) (bound _ _)

variable {G H D ι : Type*} [Group G] [Group H] [Group D]
         {K : ι → Type*} [∀ i, Group (K i)]

theorem intersection (N : Subgroup G) [N.Normal] (b : G →* H) (f : ∀ i, G →* K i)
    (π : H →* D) (I : List ι) (hs : ∀ i ∈ I, available N b f i)
    (he : ∀ y : G, (∀ i ∈ I, f i y=1) → π (b y)=1)
    (φ : A →* D) (hl : ∀ a : A, ∃ g : G, g^2∈N ∧ φ a=π (b g)) :
    Nat.card φ.range ≤ (Nat.card (torsion A 2))^(I.length+1) := by
  apply image_bound
  intro a
  obtain ⟨g,hg,ha⟩ := hl a
  rw [ha]
  exact common_exponent N b f π I hs he g hg

#print axioms doubling
#print axioms bound
#print axioms image_bound
#print axioms intersection
end Erdos1107.RootComm
