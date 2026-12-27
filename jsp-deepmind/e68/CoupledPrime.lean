import CoupledRead
namespace E68.Coupled
open Finset
noncomputable section
set_option maxHeartbeats 1850000
variable {K N n p : ℕ} {P : Row (Key K)}

theorem regular_of_sum {α : Type} {s : Finset α} {x : α} {f : α → ℚ} (hp : p.Prime)
    (hx : x ∈ s) (hs : regular p (∑ i ∈ s, f i))
    (h : ∀ y ∈ s, y ≠ x → regular p (f y)) : regular p (f x) := by
  classical
  have hh := hs.add hp (regular.neg (regular.sigma (f:=f) hp (s.erase x)
    (fun y hy => h y (mem_erase.mp hy).2 (mem_erase.mp hy).1)))
  rw [←add_sum_erase s f hx,add_assoc,add_neg_cancel,add_zero] at hh
  exact hh

theorem prime_pick (hp : N+K < p) (h : p.Prime) (hd : ∀ a, (P a).natDegree ≤ N)
    (hs : (live P N).Nonempty)
    (hc : ∀ y ∈ live P N, regular p (val P y) ∧ regular p (val P y)⁻¹) :
    ∃ x ∈ live P N, ¬ regular p ((p:ℚ)^(height x.1 - pos x.1 - 1) *
       PowerSeries.coeff (whenP p x) (jet G P)) := by
  obtain ⟨x,hx,ht⟩ := first_cell hp hs
  have h1 := (when_exact hp hx).2
  have h2 := in_live.mp hx
  have h3 := pos_lt x.1 h2.2.1
  let r := height x.1 - pos x.1 - 1
  refine ⟨x,hx,?_⟩
  rw [read_live hd h1,mul_sum]
  intro ht0
  have hreg (y) (hy : y ∈ live P N) (hyx : y ≠ x) :
      regular p ((p:ℚ)^r * portion P (whenP p x) y) := by
    rcases ht y hy hyx with hlt|⟨he,heh,hl⟩
    · exact ((regular.nat h _).pow h _).mul h (portion_after hp hy h1 hlt (hc y hy).1 h)
    · rw [he,portion_first hp hy,mul_left_comm]
      exact (hc y hy).1.mul h (regular.part_edge h (by unfold r;omega))
  have hr := regular_of_sum (f:=fun y => (p:ℚ)^r * portion P (whenP p x) y) h hx ht0 hreg
  rw [portion_first hp hx] at hr
  exact part_pole h (hc x hx).2 h2.2.2 (by unfold r;omega) hr

theorem jet_many (hd : ∀ a, (P a).natDegree ≤ N) (hs : (live P N).Nonempty) (B : ℕ) :
    ∃ n > B, PowerSeries.coeff n (jet G P) ≠ 0 := by
  let f : Cell K → ℕ := fun x => (val P x).den+(val P x).num.natAbs
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes ((live P N).sup f + N + K + B + 1)
  have hl : N+K < p := by omega
  have hc (y) (hy : y ∈ live P N) : regular p (val P y) ∧ regular p (val P y)⁻¹ := by
    have hf := le_sup (f:=f) hy
    change (val P y).den+(val P y).num.natAbs ≤ (live P N).sup f at hf
    exact ⟨regular.den (by omega),regular.inv (in_live.mp hy).2.2 (by omega)⟩
  obtain ⟨x,hx,ht⟩ := prime_pick hl h hd hs hc
  have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero (in_live.mp hx).2.1)
  have h2 := (when_exact hl hx).1
  have h3 := pos_bound x.1
  refine ⟨whenP p x,by omega,?_⟩
  intro hz
  rw [hz,mul_zero] at ht
  exact ht (regular.zero h)

#print axioms prime_pick
#print axioms jet_many
end
end E68.Coupled
