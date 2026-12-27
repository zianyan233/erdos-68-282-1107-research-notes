import NodeFour
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! 不要求权或节点为正；用整系数一次式消去有理节点，模 4 传递。 -/
namespace Erdos1107.NodeFour

def pair (a b : ℤ) := ((a%4).toNat,(b%4).toNat)

lemma choose_type (a b : ℤ) (h : ¬(2 ∣ a ∧ 2 ∣ b)) :
    pair a b ∈ types ∨ pair (-a) (-b) ∈ types := by
  have e : ∀ m : ℤ, m%4=1 → ∀ n : ℤ, pair n m ∈ types := by
    intro m hm n
    have k : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases k with h1|h1|h1|h1 <;> unfold pair <;> rw [hm,h1] <;> decide
  by_cases k : 2 ∣ b
  · have f : ∀ m : ℤ, m%4=1 → ∀ n : ℤ, 2 ∣ n → pair m n ∈ types := by
      intro m hm n hn
      rcases (by omega : n%4=0 ∨ n%4=2) with h1|h1 <;> unfold pair <;> rw [hm,h1] <;> decide
    by_cases ha : a%4=1
    · exact Or.inl (f a ha b k)
    exact Or.inr (f (-a) (by omega) (-b) (by omega))
  by_cases hb : b%4=1
  · exact Or.inl (e b hb a)
  exact Or.inr (e (-b) (by omega) (-a))

lemma kill (x : ℚ) :
    ∃ a b : ℤ, pair a b ∈ types ∧ (a:ℚ)+b*x=0 := by
  have hc : ¬(2 ∣ -x.num ∧ (2:ℤ) ∣ x.den) := by
    rintro ⟨ha,hb⟩
    have hd := Int.natAbs_dvd_natAbs.mpr (show (2:ℤ) ∣ x.num by omega)
    have he := Int.natAbs_dvd_natAbs.mpr hb
    have : 2 ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd hd (by simpa using he)
    rw [show x.num.natAbs.gcd x.den=1 from x.reduced] at this
    omega
  rcases choose_type _ _ hc with h|h
  · refine ⟨_,_,h,?_⟩
    simp [x.den_mul_eq_num]
  · refine ⟨_,_,h,?_⟩
    simp [neg_mul,x.den_mul_eq_num]

def seq : List (ℚ×ℚ) → ℕ → ℚ
  | [], _ => 0
  | (x,w)::L, i => w*x^i + seq L i

def trim (a b : ℤ) (L : List (ℚ×ℚ)) :=
  L.map (fun v => (v.1,v.2*((a:ℚ)+b*v.1)))

lemma combine (a b : ℤ) (L : List (ℚ×ℚ)) (i : ℕ) :
    seq (trim a b L) i=(a:ℚ)*seq L i+b*seq L (i+1) := by
  induction L with
  | nil => simp [seq,trim]
  | cons v L ih =>
    obtain ⟨x,w⟩ := v
    change w*((a:ℚ)+b*x)*x^i + seq (trim a b L) i=_
    rw [ih,seq,seq,pow_succ]
    ring

lemma reduce (a b x y : ℤ) :
    (a*x+b*y)%4=(((a%4).toNat*(x%4).toNat+(b%4).toNat*(y%4).toNat)%4:ℕ) := by
  rw [Int.add_emod,Int.mul_emod a x,Int.mul_emod b y,←Int.add_emod]
  push_cast
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (4:ℤ)≠0))]

def records (M : List ℕ) (L : List (ℚ×ℚ)) : Prop :=
  ∀ i (hi : i<M.length), ∃ x : ℤ, seq L i = x ∧ M[i]=(x%4).toNat

lemma shortened {M : List ℕ} {L : List (ℚ×ℚ)} (h : records M L) (a b : ℤ) :
    records (step (pair a b) M) (trim a b L) := by
  intro i hi
  have he := hi
  simp only [step,List.length_zipWith,List.length_tail] at he
  obtain ⟨x,hx,hx'⟩ := h i (by omega)
  obtain ⟨y,hy,hy'⟩ := h (i+1) (by omega)
  refine ⟨a*x+b*y,by rw [combine,hx,hy];push_cast;rfl,?_⟩
  simp only [step,List.getElem_zipWith,List.getElem_tail,hx',hy',reduce,Int.toNat_natCast,pair]

theorem incompatible (n : ℕ) (M : List ℕ) (L : List (ℚ×ℚ))
    (hm : M.length=n+2) (hl : L.length ≤ n) (ht : test n M) (h : records M L) :
    False := by
  induction n generalizing M L with
  | zero =>
    obtain rfl : L=[] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hm
    obtain ⟨a,ha,ha'⟩ := h 0 (by simp)
    obtain ⟨b,hb,hb'⟩ := h 1 (by simp)
    simp only [seq] at ha hb
    have ea : a=0 := by exact_mod_cast ha.symm
    have eb : b=0 := by exact_mod_cast hb.symm
    simp [ea,eb] at ha' hb'
    simp [ha',hb',test] at ht
  | succ n ih =>
    have aux : ∃ a b : ℤ, pair a b ∈ types ∧
        ∃ K, K.length≤n ∧ records (step (pair a b) M) K := by
      cases L with
      | nil => exact ⟨1,0,by decide,[],by simp,shortened h 1 0⟩
      | cons v L =>
        obtain ⟨x,w⟩ := v
        obtain ⟨a,b,hv,hx⟩ := kill x
        refine ⟨a,b,hv,trim a b L,by simp [trim] at *;omega,?_⟩
        intro i hi
        obtain ⟨z,hz,hz'⟩ := shortened h a b i hi
        refine ⟨z,?_,hz'⟩
        simpa only [trim,List.map_cons,seq,hx,mul_zero,zero_mul,zero_add] using hz
    obtain ⟨a,b,hv,K,hk,hh⟩ := aux
    rw [test,List.all_eq_true] at ht
    exact ih _ _ (by simp only [step,List.length_zipWith,List.length_tail];omega)
      hk (ht _ hv) hh

#print axioms kill
#print axioms combine
#print axioms shortened
#print axioms incompatible
end Erdos1107.NodeFour
