import StairIff

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair
set_option maxHeartbeats 830000

def tick (i x : ℕ) := x + i*(x % d i)

def go (i x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => tick (i+t) (go i x t)

theorem head (i x t : ℕ) : go i x (t+1) = go (i+1) (tick i x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [go,ih,go,show i+(t+1)=i+1+t by omega]

theorem bounds (i x t : ℕ) (hi : 2 ≤ i) : x ≤ go i x t ∧ go i x t ≤ x + (i+t).factorial := by
  induction t with
  | zero => simp [go]
  | succ t ih =>
    rw [go,tick,show i+(t+1)=i+t+1 by omega,Nat.factorial_succ]
    have hp : go i x t % d (i+t) ≤ (i+t).factorial := by
      exact (Nat.mod_lt _ (dpos (by omega : 2 ≤ i+t))).le.trans (Nat.sub_le _ _)
    constructor
    · omega
    · nlinarith only [ih.2,Nat.mul_le_mul_left (i+t) hp]

theorem freeze {i x : ℕ} (hi : 2 ≤ i) (hx : x < d i) :
    tick i x = (i+1)*x ∧ tick i x < d (i+1) := by
  rw [tick,Nat.mod_eq_of_lt hx]
  unfold d at hx ⊢
  rw [Nat.factorial_succ]
  constructor
  · ring
  · have ht : (i+1)*(x+2) ≤ (i+1)*i.factorial :=
      Nat.mul_le_mul_left _ (by omega)
    have he : x+i*x+2 ≤ (i+1)*i.factorial := by nlinarith
    omega

theorem small_next {i x v : ℕ} (hi : 5 ≤ i) (hl : 2*x+4 ≤ i.factorial)
    (hv : v ≤ x+i.factorial) : tick i v < d (i+1) := by
  by_cases h : v < d i
  · exact (freeze (by omega) h).2
  have ha : v % d i ≤ x+1 := by
    have he := Nat.mod_add_div v (d i)
    have hu : 1 ≤ v / d i := (Nat.le_div_iff_mul_le (dpos (by omega))).mpr (by omega)
    have hh := Nat.mul_le_mul_left (d i) hu
    have hδ : d i + 1 = i.factorial := Nat.sub_add_cancel (Nat.factorial_pos _ )
    omega
  rw [tick,show d (i+1) = (i+1)*i.factorial-1 by rw [d,Nat.factorial_succ]]
  have he : x+i.factorial+i*(x+1)+2 ≤ (i+1)*i.factorial := by
    nlinarith [Nat.mul_le_mul_left i hl]
  have hh := Nat.mul_le_mul_left i ha
  omega

def fuel (i : ℕ) := depthCap i+2

theorem final_lt {i b : ℕ} (hi : 200 ≤ i) (hb : b ≤ 2*jump i) :
    go i (b*W i) (fuel i) < d (i+fuel i) := by
  let t := depthCap i+1
  have hfac : (i+1)^t ≤ (i+t).factorial := by
    rw [← Nat.factorial_mul_ascFactorial i t]
    exact (Nat.pow_succ_le_ascFactorial (i+1) t).trans
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos i))
  have hl : 2*(b*W i)+4 ≤ (i+t).factorial := by
    apply le_trans _ hfac
    unfold t
    rw [pow_succ]
    have hp : 0 < (i+1)^depthCap i := by positivity
    nlinarith [budget hi hb]
  change go i (b*W i) (t+1) < _
  rw [go,show i+fuel i=i+t+1 by unfold fuel t;omega]
  exact small_next (by omega) hl (bounds _ _ _ (by omega)).2

#print axioms bounds
#print axioms freeze
#print axioms final_lt
end E68.Orbit
