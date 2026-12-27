import Local
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
namespace Erdos1107
open Nat

/-- 与列表定义完全对应（含零，可重复）。 -/
theorem four_iff (n : ℕ) : SumOfRPowerful 3 n ↔
    ∃ x y z w : ℕ, Full 3 x ∧ Full 3 y ∧ Full 3 z ∧ Full 3 w ∧ x+y+z+w=n := by
  constructor
  · rintro ⟨s,hs,hf,h⟩
    let t := s ++ List.replicate (4-s.length) 0
    have ht : t.length = 4 := by
      simp only [t,List.length_append,List.length_replicate]
      omega
    have htf : ∀ x ∈ t, Full 3 x := by
      intro x hx
      rcases List.mem_append.mp hx with h'|h'
      · exact hf x h'
      · have ex := (List.mem_replicate.mp h').2
        subst x
        exact Full.zero_right _
    have hsum : t.sum = n := by
      simp [t,h]
    clear_value t
    obtain _|⟨x,t⟩ := t
    · simp at ht
    obtain _|⟨y,t⟩ := t
    · simp at ht
    obtain _|⟨z,t⟩ := t
    · simp at ht
    obtain _|⟨w,t⟩ := t
    · simp at ht
    have he : t = [] := by simpa using ht
    subst t
    exact ⟨x,y,z,w,htf _ (by simp),htf _ (by simp),htf _ (by simp),htf _ (by simp),
      by simpa [add_assoc] using hsum⟩
  · rintro ⟨x,y,z,w,hx,hy,hz,hw,e⟩
    refine ⟨[x,y,z,w],by simp,?_,by simpa [add_assoc] using e⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption

def Four (n x y z w : ℕ) : Prop :=
  Full 3 x ∧ Full 3 y ∧ Full 3 z ∧ Full 3 w ∧ x+y+z+w=n

/-- 高度 H 的整数仿射关系。 -/
def BadAffine (H n : ℕ) : Prop :=
  ∃ x y z w : ℕ, Four n x y z w ∧
    ∃ a b c d t : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      |a| ≤ H ∧ |b| ≤ H ∧ |c| ≤ H ∧ |d| ≤ H ∧ |t| ≤ H ∧
      a*x+b*y+c*z+d*w=t

def HitTernary (X H n : ℕ) : Prop :=
  ∃ a b c d t : ℤ, a ≠ 0 ∧ |a| ≤ H ∧ |b| ≤ 2*H ∧ |c| ≤ 2*H ∧ |d| ≤ 2*H ∧ |t| ≤ H ∧
   ∃ y z w : ℕ, y ≤ X ∧ z ≤ X ∧ w ≤ X ∧ Full 3 y ∧ Full 3 z ∧ Full 3 w ∧
      a*n-t=b*y+c*z+d*w

lemma eliminate_first {H n X x y z w : ℕ} {a b c d t : ℤ}
    (hn : n ≤ X) (f : Four n x y z w) (ha : a ≠ 0)
    (ha' : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) (ht : |t| ≤ H)
    (e : a*x+b*y+c*z+d*w=t) : HitTernary X H n := by
  obtain ⟨_,fy,fz,fw,h⟩ := f
  refine ⟨a,a-b,a-c,a-d,t,ha,ha',?_,?_,?_,ht,y,z,w,by omega,by omega,by omega,fy,fz,fw,?_⟩
  · exact (by rw [abs_le] at ha' hb ⊢; omega)
  · exact (by rw [abs_le] at ha' hc ⊢; omega)
  · exact (by rw [abs_le] at ha' hd ⊢; omega)
  · rw [←h,←e]
    simp only [Int.natCast_add]
    ring

/-- 对所有表示量化，无须假设 x,y,z,w 不同、非零或按大小顺序。 -/
theorem compress_bad {H n X : ℕ} (hn : n ≤ X) (h : BadAffine H n) :
    HitTernary X H n := by
  obtain ⟨x,y,z,w,f,a,b,c,d,t,h0,ha,hb,hc,hd,ht,e⟩ := h
  obtain ⟨fx,fy,fz,fw,hf⟩ := f
  rcases h0 with h0|h0|h0|h0
  · exact eliminate_first hn (show Four n x y z w from ⟨fx,fy,fz,fw,hf⟩) h0 ha hb hc hd ht e
  · refine eliminate_first hn (show Four n y x z w from ⟨fy,fx,fz,fw,by omega⟩)
      h0 hb ha hc hd ht ?_
    rw [add_comm (b*y) (a*x)]
    exact e
  · refine eliminate_first hn (show Four n z x y w from ⟨fz,fx,fy,fw,by omega⟩)
      h0 hc ha hb hd ht ?_
    rw [←e]
    ring
  · refine eliminate_first hn (show Four n w x y z from ⟨fw,fx,fy,fz,by omega⟩)
      h0 hd ha hb hc ht ?_
    rw [←e]
    ring

/-- 不可压缩集合的定义中包含存在性，防止真空成立。 -/
def Hard (H n : ℕ) : Prop := SumOfRPowerful 3 n ∧ ¬BadAffine H n

theorem hard_of_cubes_not_hit {H X n : ℕ} (hn : n ≤ X)
    (hcubes : ∃ a b c d : ℕ, a^3+b^3+c^3+d^3=n)
    (h : ¬HitTernary X H n) : Hard H n := by
  obtain ⟨a,b,c,d,e⟩ := hcubes
  refine ⟨(four_iff n).mpr ⟨_,_,_,_,full_pow a 3,full_pow b 3,full_pow c 3,full_pow d 3,e⟩,
     fun bad => h (compress_bad hn bad)⟩

theorem hard_first_two {H n x y z w : ℕ} (hp : 1 ≤ H)
    (h : Hard H n) (f : Four n x y z w) : H < x ∧ H < |(x : ℤ)-y| := by
  constructor
  · by_contra! h0
    exact h.2 ⟨x,y,z,w,f,1,0,0,0,x,Or.inl one_ne_zero,by rw [abs_le]; omega,by simp,
      by simp,by simp,by rw [abs_le]; omega,by simp⟩
  · by_contra! h0
    exact h.2 ⟨x,y,z,w,f,1,-1,0,0,(x:ℤ)-y,Or.inl one_ne_zero,by rw [abs_le]; omega,by rw [abs_le]; omega,
      by simp,by simp,h0,by ring⟩

#print axioms four_iff
#print axioms compress_bad
#print axioms hard_of_cubes_not_hit
#print axioms hard_first_two
end Erdos1107
