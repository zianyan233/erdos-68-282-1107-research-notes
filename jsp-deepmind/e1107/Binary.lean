import Local
import Mathlib.Tactic.Ring
namespace Erdos1107
open Nat

/-- 在 r=2^(k+2) 时，任意自然数的 r 次幂模 4r 是 0 或 1。 -/
lemma binary_res (k x : ℕ) :
    x^(2^(k+2)) ≡ x % 2 [MOD 4*2^(k+2)] := by
  induction k with
  | zero =>
    change x^4 ≡ x % 2 [MOD 16]
    have hh : ∀ y : Fin 16, y.val^4 ≡ y.val % 2 [MOD 16] := by decide
    have h := hh ⟨x%16, Nat.mod_lt _ (by decide)⟩
    change (x%16)^4 ≡ (x%16)%2 [MOD 16] at h
    rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 16)] at h
    exact ((mod_modEq x 16).pow 4).symm.trans h
  | succ k ih =>
    let r := 2^(k+2)
    change x^r ≡ x % 2 [MOD 4*r] at ih
    rw [show k.succ+2=(k+2)+1 by omega, _root_.pow_succ 2 (k+2), pow_mul x]
    change (x^r)^2 ≡ x % 2 [MOD 4*(r*2)]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · rw [e] at ih ⊢
      obtain ⟨u,hu⟩ := modEq_zero_iff_dvd.mp ih
      apply modEq_zero_iff_dvd.mpr
      exact ⟨2*r*u^2, by rw [hu]; ring⟩
    · rw [e] at ih ⊢
      have hx : 0 < x := by omega
      have hp : 1 ≤ x^r := Nat.pow_pos hx
      obtain ⟨u,hu⟩ := (modEq_iff_dvd' hp).mp ih.symm
      have hu' : x^r = 1+4*r*u := by omega
      rw [hu']
      have hh : 1 ≤ (1+4*r*u)^2 := Nat.pow_pos (by omega)
      apply ModEq.symm
      apply (modEq_iff_dvd' hh).mpr
      refine ⟨u+2*r*u^2,?_⟩
      apply (Nat.sub_eq_iff_eq_add hh).mpr
      ring

lemma binary_full_res (k A : ℕ) (hA : Full (2^(k+2)) A) :
    let r := 2^(k+2)
    A % (4*r) = 0 ∨ A % (4*r) % 2 = 1 := by
  dsimp only
  have h : 2 ∣ 4 * 2^(k+2) := dvd_mul_of_dvd_left (by decide) _
  rw [Nat.mod_mod_of_dvd A h]
  rcases Nat.mod_two_eq_zero_or_one A with e|e
  · left
    by_cases he : A=0
    · simp [he]
    have h2 := hA 2 (mem_primeFactors.mpr ⟨prime_two,dvd_iff_mod_eq_zero.mpr e,he⟩)
    have hz := binary_res k 2
    rw [show 2%2=0 by decide] at hz
    exact dvd_iff_mod_eq_zero.mp ((modEq_zero_iff_dvd.mp hz).trans h2)
  · exact Or.inr e

def Hit (r a b w n : ℕ) : Prop :=
  (n < r) ∨ (a ≤ n ∧ n < a+r) ∨ (b ≤ n ∧ n < b+r) ∨ (w ≤ n ∧ n < w+r)

lemma four_gap {r a b : ℕ} (hr : 4 ≤ r) (he : r % 2 = 0)
    (ha : a < 4*r) (hb : b < 4*r) (h1 : a = 0 ∨ a % 2 = 1)
    (h2 : b = 0 ∨ b % 2 = 1) :
    ∃ n, r ≤ n ∧ n < 4*r ∧ ¬Hit r a b ((a+b)%(4*r)) n := by
  let w := (a+b)%(4*r)
  have hw : w=(a+b) ∨ w=a+b-4*r := by
    unfold w
    by_cases h : a+b<4*r
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega : 4*r ≤ a+b),Nat.mod_eq_of_lt (by omega)]
  by_contra h
  have h' (n : ℕ) (hn : r ≤ n) (hm : n < 4*r) : Hit r a b w n :=
    Classical.byContradiction fun h0 => h ⟨n,hn,hm,h0⟩
  have A := h' r le_rfl (by omega)
  have B := h' (2*r) (by omega) (by omega)
  have C := h' (3*r) (by omega) (by omega)
  have D := h' (4*r-1) (by omega) (by omega)
  unfold Hit at A B C D
  omega

lemma interval_of_mod {r n u t : ℕ} (hn : r ≤ n) (hm : n < 4*r)
    (hu : u < 4*r) (ht : t < r) (e : t+u ≡ n [MOD 4*r]) :
    u ≤ n ∧ n < u + r := by
  change (t+u)%(4*r)=n%(4*r) at e
  rw [Nat.mod_eq_of_lt hm] at e
  by_cases h : t+u < 4*r
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 4*r ≤ t+u),Nat.mod_eq_of_lt (by omega)] at e
    omega

lemma pure_sum_binary {k : ℕ} (xs : List ℕ) :
    ∃ t, t ≤ xs.length ∧ (xs.map (fun x => x^(2^(k+2)))).sum ≡ t [MOD 4*2^(k+2)] := by
  induction xs with
  | nil => exact ⟨0, le_rfl, ModEq.rfl⟩
  | cons x xs ih =>
    obtain ⟨t,ht,e⟩ := ih
    refine ⟨x%2+t,?_,?_⟩
    · rw [List.length_cons]; omega
    · simpa only [List.map_cons,List.sum_cons] using (binary_res k x).add e

/-- 任意两个固定的扭曲系数也不足以使 r−1 个纯幂加两项局部通用。 -/
theorem two_twists_fail (k A B : ℕ) (hA : Full (2^(k+2)) A) (hB : Full (2^(k+2)) B) :
    let r := 2^(k+2)
    ∃ n, r ≤ n ∧ n < 4*r ∧ ∀ xs : List ℕ, xs.length ≤ r-1 → ∀ x y : ℕ,
       ¬ ((xs.map (fun z => z^r)).sum + (A*x^r+B*y^r) ≡ n [MOD 4*r]) := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  have he : r%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+2 ≠ 0))
  let a := A%(4*r)
  let b := B%(4*r)
  have ha : a < 4*r := Nat.mod_lt _ (by omega)
  have hb : b < 4*r := Nat.mod_lt _ (by omega)
  obtain ⟨n,hn,hm,hgap⟩ := four_gap hr he ha hb (binary_full_res k A hA) (binary_full_res k B hB)
  refine ⟨n,hn,hm,?_⟩
  intro xs hxs x y e
  obtain ⟨t,ht,et⟩ := pure_sum_binary (k:=k) xs
  have ht' : t < r := by change xs.length ≤ r-1 at hxs; omega
  have ea := (mod_modEq A (4*r)).symm.mul (binary_res k x)
  have eb := (mod_modEq B (4*r)).symm.mul (binary_res k y)
  have eq : t+(a*(x%2)+b*(y%2)) ≡ n [MOD 4*r] := (et.add (ea.add eb)).symm.trans e
  apply hgap
  rcases Nat.mod_two_eq_zero_or_one x with ex|ex <;>
    rcases Nat.mod_two_eq_zero_or_one y with ey|ey <;>
    simp only [ex,ey,mul_zero,mul_one,zero_add,add_zero] at eq
  · have tN := eq.eq_of_lt_of_lt (by omega) hm
    omega
  · exact Or.inr (Or.inr (Or.inl (interval_of_mod hn hm hb ht' eq)))
  · exact Or.inr (Or.inl (interval_of_mod hn hm ha ht' eq))
  · have ew := ((mod_modEq (a+b) (4*r)).add_left t).trans eq
    exact Or.inr (Or.inr (Or.inr (interval_of_mod hn hm (Nat.mod_lt _ (by omega)) ht' ew)))
#print axioms two_twists_fail
end Erdos1107
