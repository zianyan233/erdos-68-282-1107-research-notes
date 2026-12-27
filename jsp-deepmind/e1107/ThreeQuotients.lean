import AllQuotients
/-! AE：留出原题第四项的连续商族。 -/
namespace Erdos1107.ThreeQuotients
open Nat Window

def Triple (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ Full 3 x ∧ Full 3 y ∧ Full 3 z ∧ x+y+z=n

theorem ladder (d m : ℕ) (hl : d≤m) (hu : m≤38*d) :
    ∃ u : ℕ, u ∣ 2160 ∧ 512*d≤6*(u*m) ∧ 6*(u*m)≤687*d := by
  by_cases h3 : 512*d ≤ 6*(3*m)
  · exact ⟨3, by decide, h3, by omega⟩
  by_cases h4 : 512*d ≤ 6*(4*m)
  · exact ⟨4, by decide, h4, by omega⟩
  by_cases h5 : 512*d ≤ 6*(5*m)
  · exact ⟨5, by decide, h5, by omega⟩
  by_cases h6 : 512*d ≤ 6*(6*m)
  · exact ⟨6, by decide, h6, by omega⟩
  by_cases h8 : 512*d ≤ 6*(8*m)
  · exact ⟨8, by decide, h8, by omega⟩
  by_cases h10 : 512*d ≤ 6*(10*m)
  · exact ⟨10, by decide, h10, by omega⟩
  by_cases h12 : 512*d ≤ 6*(12*m)
  · exact ⟨12, by decide, h12, by omega⟩
  by_cases h15 : 512*d ≤ 6*(15*m)
  · exact ⟨15, by decide, h15, by omega⟩
  by_cases h18 : 512*d ≤ 6*(18*m)
  · exact ⟨18, by decide, h18, by omega⟩
  by_cases h24 : 512*d ≤ 6*(24*m)
  · exact ⟨24, by decide, h24, by omega⟩
  by_cases h30 : 512*d ≤ 6*(30*m)
  · exact ⟨30, by decide, h30, by omega⟩
  by_cases h36 : 512*d ≤ 6*(36*m)
  · exact ⟨36, by decide, h36, by omega⟩
  by_cases h45 : 512*d ≤ 6*(45*m)
  · exact ⟨45, by decide, h45, by omega⟩
  by_cases h60 : 512*d ≤ 6*(60*m)
  · exact ⟨60, by decide, h60, by omega⟩
  by_cases h72 : 512*d ≤ 6*(72*m)
  · exact ⟨72, by decide, h72, by omega⟩
  exact ⟨90, by decide, by omega, by omega⟩

theorem identity (t k : ℤ) :
    3*(t^2-5*k^2)^3+(89*k^2+12*k*t-t^2)^3+2*(71*k^2-6*k*t-t^2)^3 =
       10368*k^5*(137*k+10*t) := by ring

theorem piece (d m w : ℕ) (hd : 0<d) (hl : 512*d≤6*m) (hu : 6*m≤687*d)
    (hwp : 0<w) (hw : Full 3 w) (hw2 : Full 3 (2*w)) (hw3 : Full 3 (3*w)) :
    Triple (w*10368*10^6*d^5*m) := by
  let k : ℤ := 10*d
  let t : ℤ := (m:ℤ)-137*d
  have hk : 0 < k := by dsimp [k]; omega
  have h1 : -31*k ≤ 6*t := by dsimp [k,t]; omega
  have h2 : 4*t ≤ -9*k := by dsimp [k,t]; omega
  have ht : t < 0 := by omega
  have h3 : 36*t^2 ≤ 961*k^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤31*k-6*t by omega)]
  have h4 : 81*k^2 ≤ 16*t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤9*k-4*t by omega)]
  have h5 := mul_le_mul_of_nonneg_left h1 hk.le
  have h6 := mul_le_mul_of_nonneg_left ht.le hk.le
  let x := t^2-5*k^2
  let y := 89*k^2+12*k*t-t^2
  let z := 71*k^2-6*k*t-t^2
  have hx : 0 < x := by dsimp [x]; nlinarith
  have hy : 0 < y := by dsimp [y]; nlinarith
  have hz : 0 < z := by dsimp [z]; nlinarith
  refine ⟨3*w*x.toNat^3,w*y.toNat^3,2*w*z.toNat^3,?_,?_,?_,
     full_mul hw3 (full_pow _ _),full_mul hw (full_pow _ _),
     full_mul hw2 (full_pow _ _),?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hwp) (Nat.pow_pos (by omega))
  · exact Nat.mul_pos hwp (Nat.pow_pos (by omega))
  · exact Nat.mul_pos (Nat.mul_pos (by decide) hwp) (Nat.pow_pos (by omega))
  · apply Int.ofNat_injective
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    rw [show (x.toNat:ℤ)=x by omega,show (y.toNat:ℤ)=y by omega,
        show (z.toNat:ℤ)=z by omega]
    push_cast
    dsimp [x,y,z,t,k]
    ring

theorem basic (d m : ℕ) (hd : 0<d) (hl : d≤m) (hu : m≤38*d) :
    Triple ((3600*d)^5*m) := by
  obtain ⟨u,hv,h1,h2⟩ := ladder d m hl hu
  obtain ⟨v,he⟩ := hv
  have hq : Smooth 30 v := by
    have h : v∣30^4 := dvd_trans (show v∣2160 from he.symm ▸ dvd_mul_left v u) (by decide)
    exact ⟨Nat.pos_of_dvd_of_pos h (by decide),fun p hp hv => hp.dvd_of_dvd_pow (hv.trans h)⟩
  have h23 (x : ℕ) (hx : Smooth 30 x) : Full 3 (x*(30^3*v)) := by
    rw [show x*(30^3*v)=30^3*(x*v) by ring]
    exact (hx.mul hq).full 3
  have hm := piece d (u*m) (30^3*v) hd h1 h2 (Nat.mul_pos (by decide) hq.1)
      (hq.full 3) (h23 2 (Smooth.of_dvd (by decide) (by decide)))
      (h23 3 (Smooth.of_dvd (by decide) (by decide)))
  have eq : 30^3*v*10368*10^6*d^5*(u*m)=(3600*d)^5*m := by
    calc
      _ = (u*v)*30^3*10368*10^6*d^5*m := by ring
      _ = _ := by rw [← he]; ring
  exact eq ▸ hm

theorem divisor (h m d : ℕ) (hh : 0<h) (hd : d∣h) (hl : d≤m) (hu : m≤38*d) :
    Triple ((3600*h)^5*m) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hh
  obtain ⟨k,rfl⟩ := hd
  have hk : 0<k^5 := Nat.pow_pos (Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hh)
  have hf : Full 3 (k^5) := full_of_le_full 3 _ (show 3≤5 by decide) (full_pow k 5)
  obtain ⟨x,y,z,hx,hy,hz,hfx,hfy,hfz,he⟩ := basic d m hd0 hl hu
  exact ⟨_,_,_,Nat.mul_pos hk hx,Nat.mul_pos hk hy,Nat.mul_pos hk hz,
    full_mul hf hfx,full_mul hf hfy,full_mul hf hfz,by
      rw [← mul_add,← mul_add,he]; ring⟩

def Dense (h : ℕ) : Prop :=
  ∀ a m : ℕ, a≤m → m≤38*a*h → ∃ d : ℕ, d∣h ∧ a*d≤m ∧ m≤38*a*d

theorem one : Dense 1 := by
  intro a m hm hu
  exact ⟨1,dvd_rfl,by simpa using hm,hu⟩

theorem Dense.extend {h : ℕ} (hh : Dense h) {b : ℕ} (hu : b≤38*h) :
    Dense (h*b) := by
  intro a m hm hma
  by_cases e : m≤38*a*h
  · obtain ⟨d,hd,h1,h2⟩ := hh a m hm e
    exact ⟨d,dvd_mul_of_dvd_left hd _,h1,h2⟩
  · have lo : a*b≤m := by
      have he := Nat.mul_le_mul_left a hu
      rw [show a*(38*h) = 38*a*h by ring] at he
      omega
    have hi : m≤38*(a*b)*h := by
      rw [show 38*(a*b)*h=38*a*(h*b) by ring]
      exact hma
    obtain ⟨d,hd,h1,h2⟩ := hh (a*b) m lo hi
    exact ⟨d*b,mul_dvd_mul hd dvd_rfl,by rwa [show a*(d*b)=a*b*d by ring],
      by rwa [show 38*a*(d*b)=38*(a*b)*d by ring]⟩

theorem small_primes (h : ℕ) (hh : 0<h)
    (hs : ∀ p : ℕ, p.Prime → p∣h → p≤38) : Dense h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases h1 : h=1
    · exact h1.symm ▸ one
    obtain ⟨p,hp,hph⟩ := Nat.exists_prime_and_dvd h1
    have hlt := hp.one_lt
    obtain ⟨k,hk⟩ := hph
    rw [Nat.mul_comm] at hk
    have hk0 : 0<k := Nat.pos_of_dvd_of_pos (show k∣h by rw [hk]; exact dvd_mul_right _ _) hh
    have hkh : k<h := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_left hlt hk0
    have hd := ih k hkh hk0 (fun q hq hqk => hs q hq (hk.symm ▸ dvd_mul_of_dvd_left hqk p))
    have h38 := hs p hp (hk.symm ▸ dvd_mul_left p k)
    rw [hk]
    exact hd.extend (by omega)

theorem entire {h : ℕ} (hh : 0<h) (hd : Dense h) (m : ℕ) (hm : 0<m) (hu : m≤38*h) :
    Triple ((3600*h)^5*m) := by
  obtain ⟨d,h1,h2,h3⟩ := hd 1 m hm (by simpa using hu)
  exact divisor h m d hh h1 (by simpa using h2) (by simpa using h3)

theorem with_tail {h : ℕ} (hh : 0<h) (hd : Dense h) (m : ℕ) (hm : 0<m) (hu : m≤38*h)
    (x : ℕ) (hx : Full 3 x) : SumOfRPowerful 3 ((3600*h)^5*m+x) := by
  obtain ⟨a,b,c,_,_,_,ha,hb,hc,he⟩ := entire hh hd m hm hu
  exact (four_iff _).mpr ⟨a,b,c,x,ha,hb,hc,hx,by rw [he]⟩

#print axioms ladder
#print axioms identity
#print axioms piece
#print axioms basic
#print axioms divisor
#print axioms Dense.extend
#print axioms small_primes
#print axioms entire
#print axioms with_tail
end Erdos1107.ThreeQuotients

