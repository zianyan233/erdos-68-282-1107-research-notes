import SplitWindow
import FlexArc
/-! 把分裂模窗口送回原义，系数 A 不必为三重数。 -/
namespace Erdos1107.Split
open Nat Flex

def covers (A H R : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ A → p ∣ R ∨ p ∣ H ∨ p^3 ∣ A

lemma fourth {A H R t : ℕ} (hc : covers A H R) (ht : R ∣ t) :
    Full 3 (H^5*A*t^3) := by
  intro p hp
  obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hp
  have h : p ∣ H → p^3 ∣ H^5*A*t^3 := fun h =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow_of_dvd h 3).trans (Nat.pow_dvd_pow _ (by decide : 3≤5))) _) _
  have u : p ∣ t → p^3 ∣ H^5*A*t^3 := fun h =>
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 3) _
  rcases pp.dvd_mul.mp pd with pa|pt
  · rcases pp.dvd_mul.mp pa with ph|pa
    · exact h (pp.dvd_of_dvd_pow ph)
    rcases hc p pp pa with pr|ph|pa'
    · exact u (pr.trans ht)
    · exact h ph
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pa' _) _
  exact u (pp.dvd_of_dvd_pow pt)

lemma triple {k v : ℕ} (hk : 0<k) (hv : 2*k ≤ 5*v) (hu : 2*v ≤ k) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧
      5*x^3+y^3+4*z^3=k^5*(980*k+720*v) := by
  let x := 4*v^2+2*k*v-k^2
  let y := 9*k^2+6*k*v-4*v^2
  let z := 4*k^2-4*k*v-4*v^2
  have h1 := Nat.mul_le_mul_left k hv
  have h2 := Nat.pow_le_pow_left hv 2
  have h3 := Nat.mul_le_mul_left k hu
  have h4 := Nat.pow_le_pow_left hu 2
  have h5 := Nat.pow_pos (n:=2) hk
  have hx : k^2<4*v^2+2*k*v := by nlinarith only [h1,h2,h5]
  have hy : 4*v^2<9*k^2+6*k*v := by
    nlinarith only [h4,h5,Nat.zero_le (k*v)]
  have hz : 4*k*v+4*v^2<4*k^2 := by nlinarith only [h3,h4,h5]
  have hl : 4*v^2 ≤ 4*k^2-4*k*v := by omega
  have hl' : 4*k*v ≤ 4*k^2 := by omega
  refine ⟨x,y,z,Nat.sub_pos_of_lt hx,Nat.sub_pos_of_lt hy,
    by unfold z;omega,?_⟩
  apply Int.ofNat_inj.mp
  unfold x y z
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hx.le,
    Nat.cast_sub hy.le,Nat.cast_sub hl,Nat.cast_sub hl']
  push_cast
  ring

lemma weighted {c : ℕ} (hc : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ 30)
    (x : ℕ) : Full 3 (30^6*c*x^3) := by
  refine full_mul ?_ (full_pow x 3)
  intro p hp
  obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp hp
  have h := (pp.dvd_mul.mp pd).elim pp.dvd_of_dvd_pow (hc p pp)
  exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd h 3).trans
    (Nat.pow_dvd_pow _ (by decide : 3≤6))) _

theorem Grid.assemble {A R H u d l h : ℕ} (g : Grid A R H u d l h)
    (hA : 0<A) (hu : 0<u) (hH : 0<H) (hR : 0<R)
    (hc : 10^70 * R^6 * H * d^36 ≤ A*u^3)
    (hd : d.Coprime 30) (hd' : 0<d) (ha : covers A H R) :
    PositiveFour (H^5*A*u^3) := by
  obtain ⟨t,ht,ht',he⟩ := g.shift hA hu hc
  obtain ⟨v,hv,hv',eq⟩ := g.linear hd hd' ht' he
  have hh := lt_of_lt_of_le (by positivity : 0<1000000*R*d^5) g.small
  obtain ⟨x,y,z,hx,hy,hz,h3⟩ := triple (by positivity) hv hv'
  have eq1 : u^3=t^3+W*l*h^5*T u t := by unfold T; rw [ht']; ring
  have e : H^5*A*u^3 = 30^6*(5*x^3+y^3+4*z^3)+H^5*A*t^3 := by
    calc
      _ = H^5*W*h^5*(A*l*T u t)+H^5*A*t^3 := by rw [eq1]; ring
      _ = _ := by rw [eq,h3]; unfold W; ring
  have h5 : ∀ p : ℕ, p.Prime → p ∣ 5 → p ∣ 30 :=
    fun _ _ h => h.trans (by decide)
  have h4 : ∀ p : ℕ, p.Prime → p ∣ 4 → p ∣ 30 :=
    fun p pp h => (pp.dvd_of_dvd_pow (show p ∣ 2^2 from h)).trans (by decide)
  have h1 : ∀ p : ℕ, p.Prime → p ∣ 1 → p ∣ 30 :=
    fun _ _ h => h.trans (one_dvd _)
  exact ⟨_,_,_,_,by positivity,by positivity,by positivity,by positivity,
    weighted h5 x,weighted h1 y,weighted h4 z,fourth ha (g.tail ht'),
    by rw [e]; ring⟩

theorem split_positive {A R H u p d : ℕ} (hp : PrimeChoice p)
    (hd : ∃ a : ℕ, d=p^a)
    (hc : (A*u*R).Coprime 30) (hpR : (u*R).Coprime p)
    (hA : 0<A) (hu : 0<u) (hR : 0<R) (ha : covers A H R)
    (h0 : A*u^2 ≤ H*d^11) (h1 : 10^70 * R^6 * H * d^36 ≤ A*u^3) :
    PositiveFour (H^5*A*u^3) := by
  obtain ⟨l,h,g⟩ := build_grid hp hd hc hpR hA hu hR h0
  obtain ⟨a,rfl⟩ := hd
  have hH : 0<H := by
    by_contra! h
    have hh := lt_of_lt_of_le (by positivity : 0<A*u^2) h0
    rw [show H=0 by omega,zero_mul] at hh
    omega
  exact g.assemble hA hu hH hR h1 (hp.cop.symm.pow_left _) (Nat.pow_pos hp.prime.pos) ha

#print axioms fourth
#print axioms triple
#print axioms weighted
#print axioms Grid.assemble
#print axioms split_positive
end Erdos1107.Split
