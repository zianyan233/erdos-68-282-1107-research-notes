import HitCost

/-! 含共享分歧对的所有元组，先付两点频率，再把两点权重改为 1。 -/
namespace Erdos1107.Hit
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] {k : ℕ}

def pin (p : ι → ℝ) (i x : ι) := if x=i then 1 else p x
def edge (p : ι → ℝ) (e : ι×ι) := p e.1*p e.2
def charge (p : ι → ℝ) (e : ι×ι) (t : Fin k → ι) :=
  edge p e * bill (pin (pin p e.1) e.2) t
def linked (E : Finset (ι×ι)) (t : Fin k → ι) :=
  ∃ e ∈ E, e.1 ∈ useSet t ∧ e.2 ∈ useSet t

lemma pin_nonneg {p : ι → ℝ} (h : ∀ i, 0≤p i) (i x : ι) : 0≤pin p i x := by
  unfold pin;split;exact zero_le_one;exact h _

lemma paid (p : ι → ℝ) (t : Fin k → ι) {i : ι} (hi : i ∈ useSet t) :
    bill p t = p i * bill (pin p i) t := by
  unfold bill
  rw [←mul_prod_erase _ _ hi,←mul_prod_erase _ (pin p i) hi,
    show pin p i i=1 by simp [pin],one_mul]
  congr 1
  refine prod_congr rfl (fun x hx => ?_)
  simp [pin,(mem_erase.mp hx).1]

lemma charge_pos {p : ι → ℝ} (h : ∀ i, 0≤p i) (e : ι×ι) (t : Fin k → ι) :
    0≤charge p e t :=
  mul_nonneg (mul_nonneg (h _) (h _)) (nonneg (pin_nonneg (pin_nonneg h _) _) _)

lemma cover {p : ι → ℝ} (h : ∀ i, 0≤p i) {E : Finset (ι×ι)}
    (hn : ∀ e ∈ E, e.1≠e.2) {t : Fin k → ι} (ht : linked E t) :
    bill p t ≤ ∑ e ∈ E, charge p e t := by
  obtain ⟨e,he,h1,h2⟩ := ht
  have hh : bill p t=charge p e t := by
    rw [paid p t h1,paid (pin p e.1) t h2,←mul_assoc]
    simp only [charge,edge,show pin p e.1 e.2=p e.2 by simp [pin,(hn e he).symm]]
  rw [hh]
  exact single_le_sum (f:=fun e => charge p e t) (fun i _ => charge_pos h i t) he

variable [Fintype ι]
lemma pin_sum {p : ι → ℝ} (h : ∀ i, 0≤p i) (i : ι) :
    ∑ x,pin p i x ≤ (∑ x,p x)+1 := by
  calc
    _ ≤ ∑ x, (p x + if x=i then (1:ℝ) else 0) := by
      refine sum_le_sum (fun x _ => ?_)
      unfold pin;split <;> simp [h x]
    _ = _ := by rw [sum_add_distrib];simp

theorem edge_cost {p : ι → ℝ} (h : ∀ i, 0≤p i) (hu : ∑ i, p i ≤ 1)
    (E : Finset (ι×ι)) (k : ℕ) :
    ∑ t : Fin k → ι, ∑ e ∈ E, charge p e t ≤ (∑ e ∈ E, edge p e)*(3+k)^k := by
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro e _
  have ht : ∑ x, pin (pin p e.1) e.2 x ≤ 3 := by
    have ha := pin_sum (pin_nonneg h e.1) e.2
    have hb := pin_sum h e.1
    linarith
  simp only [charge,←mul_sum]
  exact mul_le_mul_of_nonneg_left (cost (pin_nonneg (pin_nonneg h _) _) ht k)
    (mul_nonneg (h _) (h _))

#print axioms paid
#print axioms cover
#print axioms edge_cost
end
end Erdos1107.Hit
