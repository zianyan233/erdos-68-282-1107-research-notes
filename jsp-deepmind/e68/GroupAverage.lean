import GroupNodes
namespace E68.Grouped
open Finset HahnSeries
noncomputable section
set_option maxHeartbeats 1650000

theorem hsingle_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ) (x : ℝ) :
    ∑ i ∈ t, single x (f i) = single x (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,ih,single_add]

theorem avg_rt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ∑ j ∈ range d, (d:ℂ)⁻¹ * (rt d ^ j)^k = if d ∣ k then 1 else 0 := by
  rw [← Finset.mul_sum]
  simp_rw [← pow_mul, Nat.mul_comm _ k,pow_mul]
  have hr := root_is hd
  split
  next h =>
    rw [(hr.pow_eq_one_iff_dvd k).mpr h]
    simp [inv_mul_cancel₀ (show (d:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne')]
  next h =>
    have hz : ∑ j ∈ range d, (rt d ^ k)^j = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right
        (sub_ne_zero.mpr (mt (hr.pow_eq_one_iff_dvd k).mp h))
      rw [geom_sum_mul,← pow_mul,Nat.mul_comm k,pow_mul,hr.pow_eq_one,one_pow,sub_self]
    rw [hz,mul_zero]

theorem avg_node {i : ℕ} {d : ℕ → ℕ} (hd : 0 < d i) (k : ℕ) :
    ∑ j ∈ range (d i), unitW d ⟨i,j⟩ * (node d ⟨i,j⟩)^k =
    if d i ∣ k then single ((k/d i:ℕ)*Real.log (i.factorial:ℝ)) (1:ℂ) else 0 := by
  simp only [node,unitW,single_pow,single_mul_single,zero_add]
  rw [hsingle_sum,avg_rt hd]
  split
  next h =>
    have ht : (k:ℝ) = (↑(k / d i):ℝ) * d i := by exact_mod_cast (Nat.div_mul_cancel h).symm
    rw [nsmul_eq_mul,level,ht,mul_assoc,mul_div_cancel₀ _ (show (d i:ℝ) ≠ 0 by positivity)]
  next => rw [single_eq_zero]

def coin (a : ℕ → ℤ) (m : ℕ) : Series := single (-Real.log m) (a m:ℂ)

theorem row_rearrange (J v : Finset ℕ) (d b : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    moment (nodes d J) (node d) (unitW d) (blend v (coin a) b) k =
    ∑ i ∈ J, ∑ m ∈ v, coin a m *
      (∑ j ∈ range (d i), unitW d ⟨i,j⟩ * (node d ⟨i,j⟩)^(b m+(k+1))) := by
  rw [moment,nodes,Finset.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [blend,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

#print axioms avg_node
#print axioms row_rearrange
end
end E68.Grouped
