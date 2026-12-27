import Flex
/-! AI：只吸收给定模数之外的素因子。 -/
namespace Erdos1107.Flex
open Nat Finset

def out (s m : ℕ) : ℕ := ∏ p ∈ s.primeFactors with ¬ p ∣ m, p

lemma out_dvd (s m : ℕ) : out s m ∣ s := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd s)
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)

lemma out_pos {s : ℕ} (hs : 0<s) (m : ℕ) : 0<out s m :=
  Nat.pos_of_dvd_of_pos (out_dvd s m) hs

lemma in_out {p s m : ℕ} (hp : p.Prime) (hs : 0<s) (hd : p ∣ s) (hm : ¬p ∣ m) :
    p ∣ out s m :=
  Finset.dvd_prod_of_mem (fun x => x)
    (mem_filter.mpr ⟨mem_primeFactors.mpr ⟨hp,hd,hs.ne'⟩,hm⟩)

lemma out_coprime (s m : ℕ) : (out s m).Coprime m := by
  suffices h : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬p ∣ m) → (∏ p ∈ S,p).Coprime m by
    apply h
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    exact ⟨(mem_primeFactors.mp hs).1,hn⟩
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro h
    obtain ⟨h1,h2⟩ := h p (mem_insert_self _ _)
    rw [prod_insert hp]
    exact (h1.coprime_iff_not_dvd.mpr h2).mul_left
      (ih (fun q hq => h q (mem_insert_of_mem hq)))

lemma sq8 {u : ℕ} (h : ¬ 2 ∣ u) : u^2 ≡ 1 [MOD 8] := by
  have h' : u%8=1 ∨ u%8=3 ∨ u%8=5 ∨ u%8=7 := by omega
  apply ((Nat.mod_modEq u 8).symm.pow 2).trans
  rcases h' with h|h|h|h <;> rw [h] <;> decide

def w (j m : ℕ) := (out (S j) (2*m))^6

lemma w8 (j m : ℕ) : w j m ≡ 1 [MOD 8] := by
  have hn : ¬2 ∣ out (S j) (2*m) :=
    (Nat.prime_two.coprime_iff_not_dvd).mp
      ((out_coprime _ _).symm.of_dvd_left (dvd_mul_right _ _))
  simpa [w, ←pow_mul] using (sq8 hn).pow 3

lemma wfull (j m : ℕ) : Full 3 (w j m) :=
  full_of_le_full _ _ (by decide : 3≤6) (full_pow _ _)

lemma wunit (j m : ℕ) : (w j m).Coprime m :=
  ((out_coprime _ _).of_dvd_right (dvd_mul_left m 2)).pow_left 6

lemma w_contains {j m p : ℕ} (hp : p.Prime) (ho : p≠2)
    (hS : 0 < S j) (hs : p ∣ S j) (hm : ¬p ∣ m) : p ∣ w j m := by
  have hn : ¬p ∣ 2*m := by
    intro h
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((hp.dvd_mul.mp h).resolve_right hm))
  exact dvd_pow (in_out hp hS hs hn) (by decide : 6≠0)

lemma multiply {a d z : ℕ} (hd : Full 3 d)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ d ∨ p ∣ z) :
    Full 3 (d*a*z^3) := by
  intro p hp
  obtain ⟨hp,hp',h0⟩ := mem_primeFactors.mp hp
  have hn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h0).1).1
  have h : p ∣ d ∨ p ∣ z := by
    rcases hp.dvd_mul.mp hp' with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact Or.inl h
      · exact ha p hp h
    · exact Or.inr (hp.dvd_of_dvd_pow h)
  rcases h with h|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (hd p (mem_primeFactors.mpr ⟨hp,h,hn⟩)) _) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _

/-- b,b+1 在 m 的奇部分都是单位。 -/
def Avoid (j m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p≠2 → p ∣ m → ¬ p ∣ b j ∧ ¬ p ∣ b j + 1

lemma Spos {j : ℕ} (hj : 0 < j) : 0<S j := by unfold S b; positivity

lemma three_full {j m : ℕ} (hj : j%2=1) (ha : Avoid j m) (x y z : ℕ) (hz : 2 ∣ z) :
    Full 3 (w j m*(b j+1)*x^3) ∧ Full 3 (w j m*y^3) ∧ Full 3 (w j m*b j*z^3) := by
  have hs := Spos (show 0<j by omega)
  refine ⟨multiply (wfull j m) ?_,full_mul (wfull j m) (full_pow y _),multiply (wfull j m) ?_⟩
  · intro p hp h
    have ho : p≠2 := by rintro rfl; unfold b at h; omega
    have hh : p ∣ S j := by
      unfold S; simp only [hp.dvd_mul]; tauto
    exact Or.inl (w_contains hp ho hs hh (fun h' => (ha p hp ho h').2 h))
  · intro p hp h
    by_cases ho : p=2
    · exact Or.inr (ho ▸ hz)
    have hh : p ∣ S j := by
      unfold S; simp only [hp.dvd_mul]; tauto
    exact Or.inl (w_contains hp ho hs hh (fun h' => (ha p hp ho h').1 h))

#print axioms out_coprime
#print axioms w8
#print axioms three_full
end Erdos1107.Flex
