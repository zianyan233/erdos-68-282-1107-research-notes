import Block
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-! 允许任意正整数乘子，逐列混用整列、几何幂两种清分母法。
有限多尺度预算：每个参数是可计算的自然数；不假设 S 无理。 -/
namespace E68.Mixed
open Nat

def Smooth (U i : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ U → p ≤ i

theorem smoothPow {j b : ℕ} : Smooth (j.factorial ^ b) j := by
  intro p hp h
  exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)

theorem smoothLcm {U V i j : ℕ} (hU : Smooth U i) (hV : Smooth V j)
    (hij : i ≤ j) : Smooth (lcm U V) j := by
  intro p hp h
  have hw := h.trans (lcm_dvd (Nat.dvd_mul_right U V) (Nat.dvd_mul_left V U))
  exact (hp.dvd_mul.mp hw).elim (fun h' => (hU _ hp h').trans hij) (hV _ hp)

private theorem digitBound (l : List ℕ) (i : ℕ) (h : ∀ a ∈ l, a ≤ i) :
    l.sum ≤ i * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    exact (Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))).trans
      (by rw [add_comm])

def safe (i L : ℕ) := L - i * (log 2 L + 1)

theorem safeVal {i L p : ℕ} (hp : p.Prime) (hpi : p ≤ i) :
    safe i L ≤ (p-1) * L.factorial.factorization p := by
  rw [Nat.sub_one_mul_factorization_factorial hp]
  unfold safe
  by_cases hL : L = 0
  · simp [hL]
  apply Nat.sub_le_sub_left
  refine (digitBound (p.digits L) i (fun a ha =>
    (Nat.digits_lt_base hp.one_lt ha).le.trans hpi)).trans ?_
  rw [Nat.length_digits p L hp.one_lt hL]
  exact Nat.mul_le_mul_left i (Nat.add_le_add_right (Nat.log_anti_left (by decide) hp.two_le) 1)

theorem overlap {U i j b L t : ℕ} (hU : U ≠ 0) (hs : Smooth U i)
    (h : b*j ≤ t * safe i L) :
    gcd U (j.factorial ^ b) ∣ L.factorial ^ t := by
  have hd : 0 < gcd U (j.factorial ^ b) :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hU)
  apply (Nat.factorization_le_iff_dvd hd.ne' (pow_ne_zero _ (factorial_ne_zero _))).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hu : p ∣ U
    · have hg := (Nat.factorization_le_iff_dvd hd.ne'
        (pow_ne_zero _ (factorial_ne_zero _))).mpr (Nat.gcd_dvd_right U (j.factorial ^ b)) p
      refine hg.trans ?_
      rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < p - 1 by have := hp.two_le; omega)
      calc
        _ = b * ((p-1) * j.factorial.factorization p) := by ring
        _ ≤ b * j := Nat.mul_le_mul_left _ (by
          rw [Nat.sub_one_mul_factorization_factorial hp]; exact Nat.sub_le _ _)
        _ ≤ t * safe i L := h
        _ ≤ t * ((p-1) * L.factorial.factorization p) := Nat.mul_le_mul_left _ (safeVal hp (hs _ hp hu))
        _ = _ := by ring
    · rw [Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p ∣ gcd U (j.factorial ^ b) from fun hx => hu (hx.trans (Nat.gcd_dvd_left _ _)))]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

def Budget (M i A B : ℕ) : Prop :=
  ∃ U, U ∣ M ∧ Smooth U i ∧ A ≤ U * B

theorem init (M : ℕ) : Budget M 0 1 1 :=
  ⟨1, one_dvd _, fun _p hp hd => (hp.not_dvd_one hd).elim, le_rfl⟩

theorem close {M i A B : ℕ} (hM : 0 < M) (w : Budget M i A B) : A ≤ M * B := by
  obtain ⟨U,hu,_,ha⟩ := w
  exact ha.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hM hu))

theorem extend {M i j b L t A B : ℕ} (hM : 0 < M) (w : Budget M i A B)
    (hij : i ≤ j) (hj : j.factorial ^ b ∣ M) (h : b*j ≤ t * safe i L) :
    Budget M j (A * j.factorial ^ b) (B * L.factorial ^ t) := by
  obtain ⟨U,hu,hs,ha⟩ := w
  have hu0 : U ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hu hM)
  let V := j.factorial ^ b
  have hg : gcd U V ≤ L.factorial ^ t :=
    Nat.le_of_dvd (Nat.pow_pos (factorial_pos L)) (overlap hu0 hs h)
  refine ⟨lcm U V, Nat.lcm_dvd hu hj, smoothLcm hs smoothPow hij, ?_⟩
  calc
    _ ≤ U * B * V := Nat.mul_le_mul_right _ ha
    _ = U * V * B := by ring
    _ = gcd U V * lcm U V * B := by rw [Nat.gcd_mul_lcm]
    _ ≤ L.factorial ^ t * lcm U V * B := by gcongr
    _ = _ := by ring

#print axioms overlap
#print axioms extend
end E68.Mixed

namespace E68.Mixed
open Nat

theorem denDvd {M a k : ℕ} (ha : 1 ≤ a)
    (hd : ∀ j, a < j → j ≤ a+k → d j ∣ M) :
    (block a k).den ∣ M := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have ho := ih fun j h h' => hd j h (by omega)
    have ht : (term (a+k+1)).den ∣ M := by
      rw [denTerm (by omega : 2 ≤ a+k+1)]
      exact hd _ (by omega) (by omega)
    rw [block]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ho ht)

theorem gap {M a k : ℕ} (hM : 0 < M) (ha : 1 ≤ a)
    (h : M*(a+k)^E k < d (a+1)^k) :
    ∃ j, a < j ∧ j ≤ a+k ∧ ¬ d j ∣ M := by
  by_contra! hn
  have hd := Nat.le_of_dvd hM (denDvd (a:=a) (k:=k) ha hn)
  have h1 := Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (lossPos a k ha))
    (blockLoss a k ha)
  exact h.not_ge ((lowP a k).trans (h1.trans (Nat.mul_le_mul hd (lossLe a k ha))))

def Cover (M X : ℕ) : Prop := ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, n.factorial^k ≤ X →
  d n ∣ M ∨ n.factorial^k ∣ M

structure Test (M X a k b : ℕ) : Prop where
  start : 1 ≤ a
  expensive : M*(a+k)^E k < d (a+1)^k
  size : (a+k).factorial ^ b ≤ X

theorem takeTest {M X a k b : ℕ} (hM : 0 < M) (hc : Cover M X)
    (z : Test M X a k b) :
    ∃ j, a < j ∧ j ≤ a+k ∧ j.factorial ^ b ∣ M := by
  obtain ⟨j,hj,hj',hd⟩ := gap hM z.start z.expensive
  have ha := z.start
  exact ⟨j,hj,hj',(hc j (by omega) b
    ((Nat.pow_le_pow_left (factorial_le hj') _).trans z.size)).resolve_left hd⟩

theorem seed {M X a k b : ℕ} (hM : 0 < M) (hc : Cover M X)
    (z : Test M X a k b) :
    Budget M (a+k) ((a+1).factorial ^ b) 1 := by
  obtain ⟨j,hj,hj',hd⟩ := takeTest hM hc z
  refine ⟨_, hd, fun p hp hp' => (smoothPow p hp hp').trans hj', ?_⟩
  rw [mul_one]
  exact Nat.pow_le_pow_left (factorial_le hj) _

theorem step {M X i A B a k b L t : ℕ} (hM : 0 < M) (hc : Cover M X)
    (w : Budget M i A B) (z : Test M X a k b) (hia : i ≤ a)
    (hs : b*(a+k) ≤ t * safe i L) :
    Budget M (a+k) (A * (a+1).factorial ^ b) (B * L.factorial ^ t) := by
  obtain ⟨j,hj,hj',hd⟩ := takeTest hM hc z
  obtain ⟨U,hU,hU',hA⟩ := extend hM w (hia.trans hj.le) hd ((Nat.mul_le_mul_left _ hj').trans hs)
  exact ⟨U,hU,fun p hp hp' => (hU' p hp hp').trans hj',
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (factorial_le hj) _)).trans hA⟩

theorem twoScale {M X a k b a' k' b' L t : ℕ} (hM : 0 < M)
    (z : Test M X a k b) (z' : Test M X a' k' b') (hia : a+k ≤ a')
    (hs : b'*(a'+k') ≤ t * safe (a+k) L)
    (h : M * L.factorial^t < (a+1).factorial^b * (a'+1).factorial^b') :
    ¬ Cover M X := by
  intro hc
  have he := close hM (step hM hc (seed hM hc z) z' hia hs)
  rw [one_mul] at he
  exact h.not_ge he

#print axioms gap
#print axioms step
#print axioms twoScale
end E68.Mixed
