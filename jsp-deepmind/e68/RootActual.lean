import RootQuant
import RootFront
import RootDiv
namespace E68.Lane
open Finset E68.Vert E68.Differences
noncomputable section
set_option maxHeartbeats 1550000
variable {ι : Type} [Fintype ι] [LinearOrder ι] {H : ι → ℕ}
    {A : Deck ι} {a : ι → ℤ} {z : Row} {Z : Ser} {E : ℝ} {i : ι} {N Q m x D b : ℕ} {R : ℤ}

theorem AG (hm : 1 ≤ m) (hx : 1 < x) (hd : 1 ≤ D)
    (hq : 0 < Q) (hr : (R:ℝ) = Q*resid m 0) (hc : IsCoprime (Q:ℤ) R)
    (hu : Undo (form m x) Z) (hp : ∀ j, Bins.Paid m x D (A.j j))
    (hz : ∀ n > b, z n = 0) (ha : Small H a) (hi : ∀ j, a j ≠ 0 → j ≤ i)
    (hi' : a i ≠ 0) (hk : ∀ j, a j ≠ 0 → A.k j + 1 < N)
    (he : ∀ n, mass n (signal (form m x) D A z a) ≤ E)
    (ht : noise H (form m x) Z D E A i N < |matrix (form m x) Z D A N i|)
    (hw : ∀ n > N, n ≤ b → noise H (form m x) Z D E A i n +
      H i * |matrix (form m x) Z D A n i| < 1) :
    (projected b m x D A z a).natDegree = N ∧ z N ≠ 0 ∧
    (1 ≤ (Q:ℝ)^N * E ∨ ((Q:ℤ) ∣ z N ∧
     (Q:ℝ) * (|matrix (form m x) Z D A (N+1) i| -
       below H (matrix (form m x) Z D A) i (N+1)) ≤
       E/2 * expense Z (N+1) * (|matrix (form m x) Z D A N i| +
         noise H (form m x) Z D (E/2) A i N))) := by
  obtain ⟨hn,hc'⟩ := clear hz hu ha hi hi' (fun n => (pick _ le_rfl).trans (he n)) ht hw
  have hdeg := top_deg (m:=m) (x:=x) (D:=D) hz hk hc' hn
  refine ⟨hdeg,hn,?_⟩
  by_cases hh : 1 ≤ (Q:ℝ)^N * E
  · exact Or.inl hh
  right
  have hg := read_actual hm hx hd A hp hz a
  have hv := from_mass hg he
  obtain ⟨y,hy⟩ := lift_eval hr (projected b m x D A z a)
  rw [hdeg] at hy
  have hpos : 0 < (Q:ℝ)^N := by positivity
  have hh' : |(y:ℝ)| < 1 := by
    rw [hy,abs_mul,abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hv hpos.le).trans_lt (lt_of_not_ge hh)
  rw [force hh',Int.cast_zero,eq_comm] at hy
  have hv' := (mul_eq_zero.mp hy).resolve_left hpos.ne'
  have dv := root_dvd hr hc hv' hdeg
  rw [top_proj hz hk le_rfl] at dv
  rw [hv'] at hg
  exact ⟨dv,quant hi' hu ha hi he hg dv hn (hc' _ (Nat.lt_succ_self _))⟩

#print axioms AG
end
end E68.Lane
