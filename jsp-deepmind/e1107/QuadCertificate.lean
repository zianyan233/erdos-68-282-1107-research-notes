import QuadResidue

/-! 所有大 H，而不是 H 的一个子进程。证书用齐次等式记录，不改变原题。 -/
namespace Erdos1107.Quadrature
open Nat Filter

structure Row where
  d : ℕ
  b : ℕ
  w : ℕ
  deriving Repr

def Row.good (z : Row) (r Q : ℕ) :=
  0 < z.d ∧ 0 < z.b ∧ Full r z.d ∧
  ∀ p : ℕ, p.Prime → p ∣ Q → p ∣ z.w

def Row.eval (z : Row) (r t u : ℕ) := z.d * (t*(z.b*t+z.w*u)^r)

theorem Row.ok {z : Row} {Q r t u : ℕ} (hz : z.good r Q)
    (ht : 0<t) (hc : clean r Q t) :
    0<z.eval r t u ∧ Full r (z.eval r t u) := by
  obtain ⟨hd,hb,hf,hw⟩ := hz
  refine ⟨by unfold Row.eval; positivity,full_mul hf (clean_term hc ?_)⟩
  exact fun p pp pq pt => dvd_add (dvd_mul_of_dvd_right pt _)
    (dvd_mul_of_dvd_left (hw p pp pq) _)

theorem first_full {m Q : ℕ} (hq : m ∣ Q) (r u : ℕ) :
    Full r (m*(Q*u)^(r+1)) := by
  intro p hp
  obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hp
  have h : p ∣ Q*u := (pp.dvd_mul.mp pd).elim
    (fun h => dvd_mul_of_dvd_left (h.trans hq) _) pp.dvd_of_dvd_pow
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd h r).trans
    (Nat.pow_dvd_pow _ (Nat.le_succ _))) _

def sumRows (L : List Row) (r t u : ℕ) :=
  (L.map (fun z => z.eval r t u)).sum

structure Cert (r m : ℕ) where
  B : ℕ
  Q : ℕ
  L : List Row
  hq : 0 < Q
  hc : B.Coprime Q
  hm : m ∣ Q
  hl : L.length ≤ r
  good : ∀ z ∈ L, z.good r Q
  eqn : ∀ t u : ℕ, m*(B*t+Q*u)^(r+1) =
    m*(Q*u)^(r+1) + sumRows L r t u

theorem Cert.positive {r m H : ℕ} (z : Cert r m) (hh : z.B*z.Q^(2*r+1) < H) :
    ∃ s : List ℕ, s.length ≤ r+1 ∧ (∀ a ∈ s, 0<a ∧ Full r a) ∧ s.sum = m*H^(r+1) := by
  obtain ⟨t,u,ht,hu,hc,he⟩ := split_target z.hq z.hc hh
  have hq := z.hq
  have hm : 0 < m := Nat.pos_of_dvd_of_pos z.hm hq
  refine ⟨m*(z.Q*u)^(r+1) :: z.L.map (fun w => w.eval r t u),?_,?_,?_⟩
  · simpa using z.hl
  · intro a ha
    rcases List.mem_cons.mp ha with h|h
    · exact h.symm ▸ (show 0<m*(z.Q*u)^(r+1) ∧ Full r (m*(z.Q*u)^(r+1))
        from ⟨by positivity, first_full z.hm r u⟩)
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact Row.ok (z.good w hw) ht hc
  · rw [he]
    exact (z.eqn t u).symm

theorem Cert.original {r m H : ℕ} (z : Cert r m) (hh : z.B*z.Q^(2*r+1) < H) :
    SumOfRPowerful r (m*H^(r+1)) := by
  obtain ⟨s,hs,hf,he⟩ := z.positive hh
  exact ⟨s,hs,fun a ha => (hf a ha).2,he⟩

theorem Cert.eventually {r m : ℕ} (z : Cert r m) :
    ∀ᶠ H : ℕ in atTop, SumOfRPowerful r (m*H^(r+1)) :=
  (eventually_gt_atTop (z.B*z.Q^(2*r+1))).mono (fun _ h => z.original h)

#print axioms Row.ok
#print axioms first_full
#print axioms Cert.positive
#print axioms Cert.original
#print axioms Cert.eventually
end Erdos1107.Quadrature
