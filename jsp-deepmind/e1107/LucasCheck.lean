import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.BigOperators.Group.List.Basic
/-! BJ：完全分解 n−1 的 Lucas 证书，仅用内核自然数乘、除和取余。 -/
namespace Erdos1107.LucasCheck

def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, n => if n=0 then 1 else
      (a^(n%2) * residue p k (a*a%p) (n/2))%p

lemma value (p k a n : ℕ) (h : n<2^k) :
    (residue p k a n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing a n with
  | zero =>
    have hh : n = 0 := by rw [pow_zero] at h; omega
    rw [residue,hh,pow_zero,Nat.cast_one]
  | succ k ih =>
    rw [residue]
    split
    · next hn => rw [hn,pow_zero,Nat.cast_one]
    · have hn : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
        (by rw [pow_succ] at h; exact h)
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ _ hn,ZMod.natCast_mod,
        Nat.cast_mul,← sq,← pow_mul,← pow_add,Nat.mod_add_div]

def known : List ℕ → Prop
  | [] => True
  | p::l => p.Prime ∧ known l

lemma cover {q : ℕ} (hq : q.Prime) {l : List ℕ} (hl : known l)
    (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
    rw [List.prod_nil] at hd
    exact False.elim (hq.not_dvd_one hd)
  | cons p l ih =>
    rw [known] at hl
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hl.1).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih hl.2 h))

theorem prime (p a k : ℕ) (l : List ℕ) (hl : known l)
    (h : p-1<2^k ∧ l.prod = p-1 ∧ residue p k a (p-1) % p = 1%p ∧
      ∀ q ∈ l, residue p k a ((p-1)/q) % p ≠ 1%p) : p.Prime := by
  obtain ⟨hk,he,h1,h2⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [← value p k a _ hk,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff]
    exact h1
  · intro q hq hd
    have hm := cover hq hl (he.symm ▸ hd)
    have hu := lt_of_le_of_lt (Nat.div_le_self (p-1) q) hk
    rw [← value p k a _ hu,← Nat.cast_one (R:=ZMod p),Ne,ZMod.natCast_eq_natCast_iff]
    exact h2 q hm

theorem sample : Nat.Prime 103 :=
  prime 103 5 7 [2,3,17] ⟨by decide,by decide,by decide,trivial⟩ (by decide +kernel)

#print axioms value
#print axioms cover
#print axioms prime
#print axioms sample
end Erdos1107.LucasCheck
