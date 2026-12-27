import LanePaid
namespace E68.Lane
open Finset E68.Vert E68.Differences Polynomial
noncomputable section
set_option maxHeartbeats 1550000
variable {ι : Type} [Fintype ι] {m x D b : ℕ} {z : Row} {a : ι → ℤ}
def front (b : ℕ) (z : Row) : Polynomial ℤ :=
  ∑ i ∈ range (b+1), monomial i (z i)
def oneLane (m x D j k : ℕ) (e : ℤ) : Polynomial ℤ :=
  monomial (k+1) (e*(D:ℤ)^j) - monomial k (e*paidHead m x D j)
def projected (b m x D : ℕ) (A : Deck ι) (z : Row) (a : ι → ℤ) :=
  front b z + ∑ i, oneLane m x D (A.j i) (A.k i) (a i)

def plug (r : ℝ) := Polynomial.eval₂RingHom (Int.castRingHom ℝ) r

theorem read_one {j : ℕ} (hD : 1 ≤ D) (hp : Bins.Paid m x D j)
    (r : ℝ) (k : ℕ) (e : ℤ) :
    plug r (oneLane m x D j k e) =
      e*(r^k*((D:ℝ)^j*(r-head (form m x) j))) := by
  rw [oneLane,map_sub]
  simp only [plug,coe_eval₂RingHom,eval₂_monomial,Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,paid_exact hD hp]
  ring

theorem read_front (r : ℝ) (b : ℕ) (z : Row) :
    plug r (front b z) = Vert.eval b z r := by
  rw [front,map_sum]
  simp only [plug,coe_eval₂RingHom,eval₂_monomial,Int.coe_castRingHom,Vert.eval,re]

theorem read_actual (hm : 1 ≤ m) (hx : 1 < x) (hD : 1 ≤ D) (A : Deck ι)
    (hp : ∀ i, Bins.Paid m x D (A.j i)) (hz : ∀ n > b, z n = 0) (a : ι → ℤ) :
    value (signal (form m x) D A z a)
      (plug (resid m 0) (projected b m x D A z a)) := by
  rw [projected,map_add,map_sum,read_front]
  have h := real_bins hm hx
  apply value.add (h.made hz (by simp [form]))
  apply value.sums
  intro i _
  rw [read_one hD (hp i)]
  exact ((h.pow _).mul (h.block _ _)).scaled _

#print axioms read_one
#print axioms read_actual
end
end E68.Lane
