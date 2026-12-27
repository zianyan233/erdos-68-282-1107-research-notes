import OrbitPerm

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair
set_option maxHeartbeats 780000

theorem walk_bound {i : ℕ} (hi : 2 ≤ i) (x : ℤ) (t : ℕ) :
    x ≤ walk i t x ∧ walk i t x ≤ x+(i+t).factorial := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    have hd : 0 < (d (i+t):ℤ) := by exact_mod_cast dpos (by omega : 2 ≤ i+t)
    have hlo := Int.emod_nonneg (walk i t x) hd.ne'
    have hhi := Int.emod_lt_of_pos (walk i t x) hd
    have hle : (d (i+t):ℤ) ≤ (i+t).factorial := by exact_mod_cast Nat.sub_le _ _
    have hh := mul_le_mul_of_nonneg_left (hhi.le.trans hle)
      (by positivity : 0 ≤ (↑(i+t:ℕ):ℤ))
    rw [walk,Function.comp_apply,advance,show i+(t+1)=i+t+1 by omega,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add (i+t) 1,Nat.cast_one]
    constructor
    · exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hlo))
    · linarith only [ih.2,hh]

theorem advance_nat (i v : ℕ) : advance i v = tick i v := by
  unfold advance tick
  push_cast
  rfl

def Stable (i : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < d i

theorem stable_step {i : ℕ} {v : ℤ} (hi : 2 ≤ i) (hs : Stable i v) :
    Stable (i+1) (advance i v) ∧ advance i v = (i+1:ℤ)*v := by
  have hv : (v.toNat:ℤ) = v := Int.toNat_of_nonneg hs.1
  have hl : v.toNat < d i := by have := hs.2; omega
  obtain ⟨he,hh⟩ := freeze hi hl
  rw [← hv,advance_nat]
  exact ⟨⟨by positivity,by exact_mod_cast hh⟩,by exact_mod_cast he⟩

theorem advance_stable {i u : ℕ} {v : ℤ} (hi : 5 ≤ i) (hu : 2*u+4 ≤ i.factorial)
    (hv : -(u:ℤ) ≤ v) (hw : v ≤ u+(i.factorial:ℤ)) :
    Stable (i+1) (advance i v) := by
  by_cases h : 0 ≤ v
  · have he : (v.toNat:ℤ) = v := Int.toNat_of_nonneg h
    rw [← he,advance_nat]
    have hh : v.toNat ≤ u+i.factorial := by omega
    exact ⟨by positivity,by exact_mod_cast small_next hi hu hh⟩
  have he : d i + 1 = i.factorial := Nat.sub_add_cancel (Nat.factorial_pos _)
  have hd : 0 < (d i:ℤ) := by omega
  have hr : v % d i = v + d i := by
    rw [← Int.add_emod_right v (d i), Int.emod_eq_of_lt (by omega) (by omega)]
  have he' : d (i+1) + 1 = (i+1)*i.factorial := by
    rw [← Nat.factorial_succ]
    exact Nat.sub_add_cancel (Nat.factorial_pos _)
  have he'' : (d (i+1):ℤ)+1 = (i+1:ℤ)*i.factorial := by exact_mod_cast he'
  rw [Stable,advance,hr]
  constructor
  · have hh : (1:ℤ) ≤ i := by omega
    linarith [le_mul_of_one_le_left (by omega : (0:ℤ) ≤ v+d i) hh]
  · have hh := mul_le_mul_of_nonneg_left (by omega : v+d i ≤ (i.factorial:ℤ))
      (Nat.cast_nonneg (α:=ℤ) i)
    linarith only [he'',hh,h,show (2:ℤ) ≤ i.factorial by omega]

theorem stop {i : ℕ} (hi : 2 ≤ i) (x : ℤ) : ∃ t : ℕ, Stable (i+t) (walk i t x) := by
  let t := x.natAbs+5
  have hh : 5 ≤ i+t := by unfold t;omega
  have hu : 2*x.natAbs+4 ≤ (i+t).factorial := by
    have hl := dlarge hh
    have hm : 2*x.natAbs+4 ≤ (i+t)*(i+t+3) := by
      have hl' := Nat.mul_le_mul_left (i+t) (by omega : 2 ≤ i+t+3)
      unfold t at *;omega
    exact hm.trans (hl.trans (Nat.sub_le _ _))
  obtain ⟨ha,hb⟩ := walk_bound hi x t
  refine ⟨t+1,?_⟩
  rw [walk,Function.comp_apply,show i+(t+1)=i+t+1 by omega]
  exact advance_stable hh hu (by omega) (by omega)

theorem stable_later {i : ℕ} {x : ℤ} (hi : 2 ≤ i) {s : ℕ} (hs : Stable (i+s) (walk i s x))
    {t : ℕ} (ht : s ≤ t) : Stable (i+t) (walk i t x) ∧
    (walk i t x:ℚ)/(i+t).factorial = (walk i s x:ℚ)/(i+s).factorial := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨hs,rfl⟩
  | succ t ht ih =>
    obtain ⟨ha,hb⟩ := stable_step (by omega) ih.1
    rw [walk,Function.comp_apply,show i+(t+1)=i+t+1 by omega]
    refine ⟨ha,?_⟩
    rw [hb,← ih.2,Nat.factorial_succ]
    push_cast
    field_simp

#print axioms walk_bound
#print axioms stable_step
#print axioms stop
#print axioms stable_later
end E68.Orbit
