import GroupSelect
namespace E68.Grouped
open Finset
noncomputable section
set_option maxHeartbeats 1320000

def countP (p m : ℕ) := m.factorization p
def heightP (p i : ℕ) := i.factorial.factorization p

def Mark (p l : ℕ) (x : ℝ) : Prop :=
  ∀ m i k : ℕ, 0 < m → x*(i.factorial:ℝ)^k = m → countP p m + l = k*heightP p i

variable {v J : Finset ℕ} {p i m k l : ℕ} {x : ℝ} {a : ℕ → ℤ}

theorem mark_of (hm : 0 < m) (he : x*(i.factorial:ℝ)^k = m)
    (hf : countP p m + l = k*heightP p i) : Mark p l x := by
  intro n j b hn hg
  have hw : (m:ℝ)*(j.factorial:ℝ)^b = (n:ℝ)*(i.factorial:ℝ)^k := by
    rw [← he,← hg];ring
  have hh : m*j.factorial^b=n*i.factorial^k := by exact_mod_cast hw
  have ht := congrArg (fun z : ℕ => z.factorization p) hh
  rw [Nat.factorization_mul hm.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _)),
      Nat.factorization_mul hn.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _)),
      Nat.factorization_pow,Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at ht
  unfold countP heightP at *
  omega

theorem mark_ex (hv : ∀ m ∈ v, 0 < m)
    (he : rowCount J v (heightP p) (countP p) a l x ≠ 0) : Mark p l x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨m,hm,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  unfold piece at hh
  split at hh
  next h => exact mark_of (hv m hm) h.2 (Nat.div_mul_cancel h.1).symm
  exact False.elim (hh rfl)

theorem not_nat (hx : 0 < x) (hl : 0 < l) (h : Mark p l x) (m : ℕ) : x ≠ m := by
  intro he
  have hm : 0 < m := by exact_mod_cast hx.trans_eq he
  have hh := h m 2 0 hm (by simpa using he)
  omega

open scoped Classical in
def item (a : ℕ → ℤ) (m i : ℕ) (x : ℝ) : ℤ :=
  if ∃ k : ℕ, 0 < k ∧ x*(i.factorial:ℝ)^k = m then a m else 0

def budget (v : Finset ℕ) (a : ℕ → ℤ) (x : ℝ) (N : ℕ) : ℤ :=
  ∑ i ∈ Icc 2 N, ∑ m ∈ v, item a m i x

theorem match_item (h : Mark p l x) (hl : 0 < l) (hm : 0 < m) :
    item a m i x = piece a (heightP p) (countP p) m i l x := by
  classical
  unfold item piece
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨k,_,hk⟩
    have he := h m i k hm hk
    have hd : 0 < heightP p i := by
      by_contra! hd
      rw [Nat.eq_zero_of_le_zero hd,mul_zero] at he
      omega
    rw [he,Nat.mul_div_cancel _ hd]
    exact ⟨dvd_mul_left _ _,hk⟩
  rintro ⟨h1,h2⟩
  refine ⟨_,?_,h2⟩
  have h3 := Nat.div_mul_cancel h1
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,zero_mul] at h3
  omega

#print axioms mark_ex
#print axioms match_item
#print axioms not_nat
end
end E68.Grouped
