import Local
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! m 不可表时，b≤r，原义的任意表示都在 p 处本原；射线回落检验。 -/
namespace Erdos1107.Ray
open Nat

theorem down {r x m p b : ℕ} (hp : p.Prime) (hm : m<p)
    (hx : x ≤ m) (hf : Full r (p^b*x)) : Full r x := by
  intro q hq
  obtain ⟨hpr,hd,hn⟩ := mem_primeFactors.mp hq
  have hlt := (le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans_lt (hx.trans_lt hm)
  have hc := ((coprime_primes hpr hp).mpr hlt.ne).pow_left r |>.pow_right b
  exact hc.dvd_of_dvd_mul_left (hf q (mem_primeFactors.mpr
    ⟨hpr,dvd_mul_of_dvd_right hd _,mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn⟩))

private lemma divideList {r p b m : ℕ} (hp : p.Prime) (hm : m<p)
    (hb : b≤r) (l : List ℕ) (hx : ∀ a ∈ l, Full r a ∧ p ∣ a)
    (he : l.sum=p^b*m) :
    ∃ t : List ℕ, t.length=l.length ∧ (∀ a ∈ t, Full r a) ∧ t.sum=m := by
  induction l generalizing m with
  | nil =>
    have ha := Nat.pow_pos hp.pos (n:=b)
    simp only [List.sum_nil] at he
    have h0 : m=0 := (Nat.mul_eq_zero.mp he.symm).resolve_left ha.ne'
    exact ⟨[],rfl,by simp,by simp [h0]⟩
  | cons a l ih =>
    obtain ⟨ha,hd⟩ := hx a (by simp)
    have hc : p^b ∣ a := by
      by_cases az : a = 0
      · simp [az]
      exact (Nat.pow_dvd_pow _ hb).trans (ha p (mem_primeFactors.mpr ⟨hp,hd,az⟩))
    obtain ⟨x,rfl⟩ := hc
    rw [List.sum_cons] at he
    have hf := Nat.pow_pos hp.pos (n:=b)
    have hx' : x ≤ m := Nat.le_of_mul_le_mul_left
      ((Nat.le_add_right _ l.sum).trans_eq he) hf
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hx'
    have he' : l.sum = p^b*y := by
      rw [hy,mul_add] at he
      exact Nat.add_left_cancel he
    obtain ⟨t,ht,hf',hs⟩ := ih (by omega)
      (fun k hk => hx k (List.mem_cons_of_mem _ hk)) he'
    refine ⟨x::t,by simp [ht],?_,by simp [hs,hy]⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hh
    · exact down hp hm hx' ha
    · exact hf' k hh

theorem primitive {r p b m : ℕ} (hp : p.Prime) (hm : m<p)
    (hb : b≤r) (bad : ¬ SumOfRPowerful r m)
    {l : List ℕ} (hl : l.length ≤ r+1)
    (hx : ∀ a ∈ l, Full r a) (he : l.sum=m*p^b) :
    ∃ a ∈ l, ¬ p ∣ a := by
  by_contra h
  have h1 : ∀ a ∈ l, Full r a ∧ p ∣ a :=
    fun a ha => ⟨hx a ha,Classical.byContradiction (fun hd => h ⟨a,ha,hd⟩)⟩
  obtain ⟨t,ht,hf,hs⟩ := divideList hp hm hb l h1 (he.trans (Nat.mul_comm _ _))
  exact bad ⟨t,ht.le.trans hl,hf,hs⟩

def modulus (r m : ℕ) := (m.factorial)^(r+1)

theorem pull {r x z m : ℕ} (hx : x ≤ m) (hz : Full r z)
    (hc : z ≡ x [MOD modulus r m]) : Full r x := by
  intro p hp
  obtain ⟨pp,hd,hn⟩ := mem_primeFactors.mp hp
  have hm : p ∣ m.factorial := dvd_factorial pp.pos
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hx)
  have hm1 : p^r ∣ modulus r m := (pow_dvd_pow_of_dvd hm r).trans
    (Nat.pow_dvd_pow _ (Nat.le_succ _))
  apply (hc.dvd_iff hm1).mp
  by_cases h : z=0
  · simp [h]
  have hm2 : p ∣ modulus r m := dvd_pow hm (Nat.succ_ne_zero _)
  exact hz p (mem_primeFactors.mpr ⟨pp,(hc.dvd_iff hm2).mpr hd,h⟩)

private lemma member_le {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hh
    · exact Nat.le_add_right _ _
    · exact (ih hh).trans (Nat.le_add_left _ _)

theorem descend {r m c : ℕ} {ι : Type} {L : List ι} {z x : ι → ℕ}
    (hc : c≠0) (hl : L.length ≤ r+1) (hs : (L.map x).sum=m)
    (hz : ∀ i ∈ L, Full r (z i))
    (he : ∀ i ∈ L, c*z i ≡ c*x i [MOD c*modulus r m]) :
    SumOfRPowerful r m := by
  refine ⟨L.map x,by simpa using hl,?_,hs⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hu := member_le ha
  exact pull (hu.trans_eq hs) (hz i hi) (Nat.ModEq.mul_left_cancel' hc (he i hi))

#print axioms down
#print axioms primitive
#print axioms pull
#print axioms descend
end Erdos1107.Ray
