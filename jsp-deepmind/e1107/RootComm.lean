import Mathlib.GroupTheory.Commutator.Basic

/-! 多个二次子域不必线性无关。每次只要能固定一个旧号、翻转新号。 -/
namespace Erdos1107.RootComm
variable {G H ι : Type*} [Group G] [Group H]
         {K : ι → Type*} [∀ i, Group (K i)]

def twist (x s : G) := x*(s*x*s⁻¹)⁻¹

lemma no_return {L : Type*} [Group L] (φ : G →* L) {x : G} (hx : φ x=1) (s : G) :
    φ (twist x s)=1 := by simp [twist,hx]

variable (N : Subgroup G) [N.Normal] (b : G →* H) (f : ∀ i, G →* K i)

def available (i : ι) : Prop :=
  ∃ s : G, ∀ x ∈ N, b (s*x*s⁻¹)=(b x)⁻¹ ∧ f i (s*x*s⁻¹)=f i x

lemma isolate (I : List ι) (hs : ∀ i ∈ I, available N b f i) {g : G} (hg : g ∈ N) :
    ∃ y ∈ N, b y=(b g)^(2^I.length) ∧ ∀ i ∈ I, f i y=1 := by
  induction I with
  | nil => exact ⟨g,hg,by simp,by simp⟩
  | cons j I ih =>
    obtain ⟨x,hx,hb,hf⟩ := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    obtain ⟨s,hs'⟩ := hs j (List.mem_cons_self ..)
    obtain ⟨h1,h2⟩ := hs' x hx
    have hn : s*x*s⁻¹ ∈ N := Subgroup.Normal.conj_mem x hx s
    refine ⟨twist x s,N.mul_mem hx (N.inv_mem hn),?_,?_⟩
    · rw [twist,map_mul,map_inv,h1,inv_inv,←sq,hb,←pow_mul,List.length_cons,Nat.pow_succ]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [twist,map_mul,map_inv,h2,mul_inv_cancel]
    exact no_return _ (hf i hi) _

theorem common_exponent {D : Type*} [Group D] (π : H →* D)
    (I : List ι) (hs : ∀ i ∈ I, available N b f i)
    (he : ∀ y : G, (∀ i ∈ I, f i y=1) → π (b y)=1)
    (g : G) (hg : g^2 ∈ N) :
    (π (b g))^(2^(I.length+1))=1 := by
  obtain ⟨y,_,hb,hf⟩ := isolate N b f I hs hg
  have h := he y hf
  rw [hb,map_pow,map_pow,map_pow,←pow_mul] at h
  rw [Nat.pow_succ']
  exact h

#print axioms no_return
#print axioms isolate
#print axioms common_exponent
end Erdos1107.RootComm
