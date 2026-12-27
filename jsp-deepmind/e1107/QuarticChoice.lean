import QuarticTrack
namespace Erdos1107.Twist

def Parity (f : Coeff) : Prop :=
  (f.a:ZMod 2)=1 ∧ (f.b:ZMod 2)=0 ∧ (f.d:ZMod 2)-f.t=1 ∧
  (f.d:ZMod 2)+f.t=1 ∧ (f.w:ZMod 2)=0

lemma track_two {f : Coeff} (hf : Parity f) (j : ℕ) :
    let t := run f j
    (t.X:ZMod 2)=1 ∧ (t.Y:ZMod 2)=1 ∧ (t.Z:ZMod 2)=1 := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    obtain ⟨ha,hb,hd,ht,hw⟩ := hf
    dsimp only [run,step]
    push_cast
    simp [h1,h2,h3,ha,hb,hw,hd,ht]

def c0 (l : ℤ) : Coeff :=
  ⟨4*l^2+4*l-1,4*l*(1-2*l),(1-2*l)^2,4*l*(4*l-1),(4*l-1)*(2-4*l),4*l⟩
def c2 (l : ℤ) : Coeff :=
  ⟨2*l^2+4*l+1,-l*(4*l+2),2*l^2,(2*l+1)*(4*l+1),-2*l*(4*l+1),2*l+1⟩

theorem ok0 (l : ℤ) : Valid (4*l-1) 1 4 (c0 l) ∧ Parity (c0 l) := by
  constructor
  · simp only [Valid,c0,basic]
    refine ⟨by decide,?_,?_,?_,?_,?_,?_⟩ <;> ring
  · unfold Parity c0
    push_cast
    generalize (l:ZMod 2)=u
    revert u
    decide

theorem ok2 (l : ℤ) : Valid (4*l+1) 1 8 (c2 l) ∧ Parity (c2 l) := by
  constructor
  · simp only [Valid,c2,basic]
    refine ⟨by decide,?_,?_,?_,?_,?_,?_⟩ <;> ring
  · unfold Parity c2
    push_cast
    generalize (l:ZMod 2)=u
    revert u
    decide

theorem ok8 (j : ℤ) : Valid (2*j+1) 8 1 (basic (2*j+1) 8) ∧ Parity (basic (2*j+1) 8) := by
  constructor
  · simp [Valid]
  · unfold Parity basic
    push_cast
    generalize (j:ZMod 2)=u
    revert u
    decide

theorem params {m : ℕ} (hm : 9≤m) :
    ∃ j q : ℕ, ∃ s : ℤ, ∃ f : Coeff,
      m=2*j+1+q ∧ (q=1 ∨ q=8) ∧ (s=1 ∨ s=4 ∨ s=8) ∧
      Valid (2*(j:ℤ)+1) q s f ∧ Parity f := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, m=4*j ∨ m=4*j+2 ∨ m=2*j+1+8 := by
    by_cases h : m%2=0
    · exact ⟨m/4,by omega⟩
    · exact ⟨(m-9)/2,by omega⟩
  rcases hj with h|h|h
  · refine ⟨2*j-1,1,4,c0 j,by omega,by decide,by decide,?_⟩
    rw [show 2*((2*j-1:ℕ):ℤ)+1=4*(j:ℤ)-1 by omega]
    exact ok0 _
  · refine ⟨2*j,1,8,c2 j,by omega,by decide,by decide,?_⟩
    rw [show 2*((2*j:ℕ):ℤ)+1=4*(j:ℤ)+1 by omega]
    exact ok2 _
  · exact ⟨j,8,1,_,h,by decide,by decide,ok8 _⟩

#print axioms track_two
#print axioms ok0
#print axioms ok2
#print axioms ok8
#print axioms params
end Erdos1107.Twist
