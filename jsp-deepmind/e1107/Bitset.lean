import Affine

namespace Erdos1107
open Nat

/-- 支持集合由自然数的位表示；每步重新用原列表，允许重复。 -/
def shiftUnion (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (u <<< x) ||| shiftUnion u xs

lemma shift_mem (u n : ℕ) (xs : List ℕ) :
    (shiftUnion u xs).testBit n = true ↔
    ∃ x ∈ xs, ∃ y, u.testBit y = true ∧ x+y=n := by
  induction xs with
  | nil => simp [shiftUnion]
  | cons a xs ih =>
    rw [shiftUnion,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨h,e⟩|⟨x,hx,y,hy,e⟩)
      · exact ⟨a,by simp,n-a,e,by omega⟩
      · exact ⟨x,List.mem_cons_of_mem a hx,y,hy,e⟩
    · rintro ⟨x,hx,y,hy,e⟩
      rcases List.mem_cons.mp hx with rfl|h
      · exact Or.inl ⟨by omega,by rwa [show n-x=y by omega]⟩
      · exact Or.inr ⟨x,h,y,hy,e⟩

def layers (xs : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => shiftUnion (layers xs k) xs

lemma layers_spec (xs : List ℕ) (k n : ℕ) :
    (layers xs k).testBit n = true ↔
    ∃ s : List ℕ, s.length=k ∧ (∀ x ∈ s, x ∈ xs) ∧ s.sum = n := by
  induction k generalizing n with
  | zero =>
    rw [layers,show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
    simp
  | succ k ih =>
    rw [layers,shift_mem]
    constructor
    · rintro ⟨x,hx,y,hy,e⟩
      obtain ⟨s,hl,ha,hs⟩ := (ih y).mp hy
      refine ⟨x::s, by simp [hl],?_,by simpa [hs] using e⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact hx
      · exact ha z h
    · rintro ⟨s,hl,ha,hs⟩
      cases s with
      | nil => simp at hl
      | cons x s =>
        exact ⟨x,ha _ List.mem_cons_self,s.sum,(ih _).mpr ⟨s, by simpa using hl,
          fun z h => ha z (List.mem_cons_of_mem _ h),rfl⟩,by simpa using hs⟩

lemma four_bit_iff {n : ℕ} {xs : List ℕ}
    (ha : ∀ x ∈ xs, Full 3 x) (hb : ∀ x ≤ n, Full 3 x → x ∈ xs) :
    (layers xs 4).testBit n = true ↔ SumOfRPowerful 3 n := by
  rw [layers_spec]
  constructor
  · rintro ⟨s,hl,hf,hs⟩
    exact ⟨s,by omega,fun x hx => ha x (hf x hx),hs⟩
  · intro h
    obtain ⟨x,y,z,w,hx,hy,hz,hw,e⟩ := (four_iff n).mp h
    refine ⟨[x,y,z,w],rfl,?_,by simpa [add_assoc] using e⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> apply hb <;> omega

/-- 单素数剥离：每次可去掉 p³、p⁴ 或 p⁵，剩余仍 3-full。 -/
lemma strip_cube {n p : ℕ} (h : Full 3 n) (hn : n ≠ 0) (pp : p.Prime) (hp : p ∣ n) :
    ∃ e ∈ ([3,4,5] : List ℕ), ∃ z, n=p^e*z ∧ Full 3 z := by
  have aux (e z : ℕ) (he : n=p^e*z) (hz : p ∣ z → p^3 ∣ z) : Full 3 z := by
    intro q hq
    obtain ⟨qq,qd,_⟩ := mem_primeFactors.mp hq
    by_cases heq : q=p
    · subst q
      exact hz qd
    have hq' : q ∣ n := by rw [he]; exact dvd_mul_of_dvd_right qd _
    have hq3 := h q (mem_primeFactors.mpr ⟨qq,hq',hn⟩)
    rw [he] at hq3
    exact ((((coprime_primes qq pp).mpr heq).pow_left 3).pow_right e).dvd_of_dvd_mul_left hq3
  obtain ⟨z,hz⟩ := h p (mem_primeFactors.mpr ⟨pp,hp,hn⟩)
  by_cases d : p ∣ z
  · obtain ⟨w,hw⟩ := d
    have e4 : n=p^4*w := by rw [hz,hw]; ring
    by_cases d' : p ∣ w
    · obtain ⟨v,hv⟩ := d'
      have e5 : n=p^5*v := by rw [e4,hv]; ring
      by_cases d'' : p ∣ v
      · obtain ⟨u,hu⟩ := d''
        exact ⟨3,by simp,z,hz,aux _ z hz (fun _ => ⟨u,by rw [hw,hv,hu]; ring⟩)⟩
      · exact ⟨5,by simp,v,e5,aux _ v e5 (fun h' => (d'' h').elim)⟩
    · exact ⟨4,by simp,w,e4,aux _ w e4 (fun h' => (d' h').elim)⟩
  · exact ⟨3,by simp,z,hz,aux _ z hz (fun h' => (d h').elim)⟩

theorem complete_table {N P : ℕ} {xs ps : List ℕ}
    (h0 : 0 ∈ xs) (h1 : 1 ∈ xs) (hN : N < P^3)
    (pr : ∀ p : Fin P, p.val.Prime → p.val ∈ ps)
    (cl : ∀ z ∈ xs, ∀ p ∈ ps, ∀ e ∈ ([3,4,5] : List ℕ), p^e*z ≤ N → p^e*z ∈ xs) :
    ∀ n ≤ N, Full 3 n → n ∈ xs := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hf
    by_cases hz : n=0
    · exact hz.symm ▸ h0
    by_cases ho : n=1
    · exact ho.symm ▸ h1
    obtain ⟨p,pp,pd⟩ := exists_prime_and_dvd ho
    have p3 := hf p (mem_primeFactors.mpr ⟨pp,pd,hz⟩)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) p3
    have plt : p < P := by
      by_contra! h
      have he := Nat.pow_le_pow_left h 3
      omega
    have pm : p ∈ ps := pr ⟨p,plt⟩ pp
    obtain ⟨e,he,t,et,ht⟩ := strip_cube hf hz pp pd
    have he1 : 1 ≤ e := by simp at he; omega
    have he2 : 1 < p^e := pp.one_lt.trans_le (Nat.le_self_pow (by omega) _)
    have ht0 : t ≠ 0 := fun h => hz (by simp [et,h])
    have hh : t < n := by
      rw [et]
      simpa using Nat.mul_lt_mul_of_pos_right he2 (Nat.pos_of_ne_zero ht0)
    rw [et]
    exact cl t (ih t hh (by omega) ht) p pm e he (et ▸ hn)

#print axioms layers_spec
#print axioms four_bit_iff
#print axioms complete_table
end Erdos1107
