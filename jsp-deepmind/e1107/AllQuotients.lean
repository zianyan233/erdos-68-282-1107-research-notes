import Pencils
import Mesh

/-! AD：有稠密除数的 h，(3888h)^5 m 对所有 m=1,…,100h 可表。 -/
namespace Erdos1107.Quotients
open Nat Window

theorem ladder (d m : ℕ) (hl : d≤m) (hu : m≤100*d) :
    ∃ u : ℕ, 0<u ∧ u ∣ 5184 ∧ 439*d≤u*m ∧ u*m≤601*d := by
  by_cases h6 : 439*d ≤ 6*m
  · exact ⟨6, by decide, by decide, h6, by omega⟩
  by_cases h8 : 439*d ≤ 8*m
  · exact ⟨8, by decide, by decide, h8, by omega⟩
  by_cases h9 : 439*d ≤ 9*m
  · exact ⟨9, by decide, by decide, h9, by omega⟩
  by_cases h12 : 439*d ≤ 12*m
  · exact ⟨12, by decide, by decide, h12, by omega⟩
  by_cases h16 : 439*d ≤ 16*m
  · exact ⟨16, by decide, by decide, h16, by omega⟩
  by_cases h18 : 439*d ≤ 18*m
  · exact ⟨18, by decide, by decide, h18, by omega⟩
  by_cases h24 : 439*d ≤ 24*m
  · exact ⟨24, by decide, by decide, h24, by omega⟩
  by_cases h27 : 439*d ≤ 27*m
  · exact ⟨27, by decide, by decide, h27, by omega⟩
  by_cases h36 : 439*d ≤ 36*m
  · exact ⟨36, by decide, by decide, h36, by omega⟩
  by_cases h48 : 439*d ≤ 48*m
  · exact ⟨48, by decide, by decide, h48, by omega⟩
  by_cases h64 : 439*d ≤ 64*m
  · exact ⟨64, by decide, by decide, h64, by omega⟩
  by_cases h81 : 439*d ≤ 81*m
  · exact ⟨81, by decide, by decide, h81, by omega⟩
  by_cases h108 : 439*d ≤ 108*m
  · exact ⟨108, by decide, by decide, h108, by omega⟩
  by_cases h144 : 439*d ≤ 144*m
  · exact ⟨144, by decide, by decide, h144, by omega⟩
  by_cases h162 : 439*d ≤ 162*m
  · exact ⟨162, by decide, by decide, h162, by omega⟩
  by_cases h216 : 439*d ≤ 216*m
  · exact ⟨216, by decide, by decide, h216, by omega⟩
  by_cases h288 : 439*d ≤ 288*m
  · exact ⟨288, by decide, by decide, h288, by omega⟩
  by_cases h324 : 439*d ≤ 324*m
  · exact ⟨324, by decide, by decide, h324, by omega⟩
  by_cases h432 : 439*d ≤ 432*m
  · exact ⟨432, by decide, by decide, h432, by omega⟩
  exact ⟨576, by decide, by decide, by omega, by omega⟩

theorem scale {s n : ℕ} (hs : Full 3 s) (hn : SumOfRPowerful 3 n) :
    SumOfRPowerful 3 (s*n) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := (four_iff _).mp hn
  exact (four_iff _).mpr ⟨_,_,_,_,full_mul hs ha,full_mul hs hb,
    full_mul hs hc,full_mul hs hd,by ring⟩

theorem piece (d m w : ℕ) (hl : 439*d≤m) (hu : m≤601*d)
    (hw : Full 3 w) (hw3 : Full 3 (3*w)) :
    SumOfRPowerful 3 (w*32*54^6*d^5*m) := by
  let a : ℤ := 54*d
  let t : ℤ := (m:ℤ)-547*d
  have ha : 0 ≤ a := by dsimp [a]; omega
  have h1 : -2*a ≤ t := by dsimp [a,t]; omega
  have h2 : t ≤ a := by dsimp [a,t]; omega
  have h3 : t^2 ≤ 4*a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (show t≤2*a by omega))]
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h5 := mul_le_mul_of_nonneg_left h2 ha
  let x := t^2+2*a^2
  let y := 22*a^2-2*a*t-t^2
  let z := 10*a^2-4*a*t-t^2
  let b := 18*a^2+6*a*t-t^2
  have hx : 0 ≤ x := by dsimp [x]; nlinarith
  have hy : 0 ≤ y := by dsimp [y]; nlinarith
  have hz : 0 ≤ z := by dsimp [z]; nlinarith
  have hb : 0 ≤ b := by dsimp [b]; nlinarith
  refine (four_iff _).mpr ⟨_,_,_,_,full_mul hw3 (full_pow x.toNat 3),
    full_mul hw (full_pow y.toNat 3),full_mul hw (full_pow z.toNat 3),
    full_mul hw (full_pow b.toNat 3),?_⟩
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [show (x.toNat:ℤ)=x by omega,show (y.toNat:ℤ)=y by omega,
      show (z.toNat:ℤ)=z by omega,show (b.toNat:ℤ)=b by omega]
  push_cast
  dsimp [x,y,z,b,t,a]
  ring

theorem basic (d m : ℕ) (hl : d≤m) (hu : m≤100*d) :
    SumOfRPowerful 3 ((3888*d)^5*m) := by
  obtain ⟨u,_,hv,h1,h2⟩ := ladder d m hl hu
  obtain ⟨v,he⟩ := hv
  have hq : Smooth 6 v := by
    have hv : v∣6^6 := dvd_trans (show v∣5184 from he.symm ▸ dvd_mul_left v u)
      (by decide)
    refine ⟨Nat.pos_of_dvd_of_pos hv (by decide),fun p hp h => ?_⟩
    exact hp.dvd_of_dvd_pow (h.trans hv)
  have h3 : Smooth 6 3 := Smooth.of_dvd (by decide) (by decide)
  have he' : Full 3 (3*(6^3*v)) := by
    rw [show 3*(6^3*v)=6^3*(3*v) by ring]
    exact (h3.mul hq).full 3
  have hm := piece d (u*m) (6^3*v) h1 h2 (hq.full 3) he'
  have eq : 6^3*v*32*54^6*d^5*(u*m)=(3888*d)^5*m := by
    calc
      _ = (u*v)*6^3*32*54^6*d^5*m := by ring
      _ = _ := by rw [← he]; ring
  exact eq ▸ hm

/-- 不要求 h 光滑。只要求在 m/100 到 m 之间有一个 h 的除数。 -/
theorem divisor (h m d : ℕ) (hd : d∣h) (hl : d≤m) (hu : m≤100*d) :
    SumOfRPowerful 3 ((3888*h)^5*m) := by
  obtain ⟨k,rfl⟩ := hd
  have hf : Full 3 (k^5) := full_of_le_full 3 _ (show 3≤5 by decide) (full_pow k 5)
  have he := scale hf (basic d m hl hu)
  rwa [show k^5*((3888*d)^5*m)=(3888*(d*k))^5*m by ring] at he

/-- 用公共分母参数化有理数，避免只在整数点无空档。 -/
def Dense (h : ℕ) : Prop :=
  ∀ a m : ℕ, a≤m → m≤100*a*h → ∃ d : ℕ, d∣h ∧ a*d≤m ∧ m≤100*a*d

theorem one : Dense 1 := by
  intro a m hm hu
  exact ⟨1,dvd_rfl,by simpa using hm,hu⟩

theorem Dense.extend {h : ℕ} (hh : Dense h) {b : ℕ} (hu : b≤100*h) :
    Dense (h*b) := by
  intro a m hm hma
  by_cases e : m≤100*a*h
  · obtain ⟨d,hd,h1,h2⟩ := hh a m hm e
    exact ⟨d,dvd_mul_of_dvd_left hd _,h1,h2⟩
  · have lo : a*b≤m := by
      have he := Nat.mul_le_mul_left a hu
      rw [show a*(100*h) = 100*a*h by ring] at he
      omega
    have hi : m≤100*(a*b)*h := by
      rw [show 100*(a*b)*h=100*a*(h*b) by ring]
      exact hma
    obtain ⟨d,hd,h1,h2⟩ := hh (a*b) m lo hi
    exact ⟨d*b,mul_dvd_mul hd dvd_rfl,by rwa [show a*(d*b)=a*b*d by ring],
      by rwa [show 100*a*(d*b)=100*(a*b)*d by ring]⟩

theorem small_primes (h : ℕ) (hh : 0<h)
    (hs : ∀ p : ℕ, p.Prime → p∣h → p≤100) : Dense h := by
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
    have h100 := hs p hp (hk.symm ▸ dvd_mul_left p k)
    rw [hk]
    exact hd.extend (by omega)

theorem entire {h : ℕ} (hd : Dense h) (m : ℕ) (hm : 0<m) (hu : m≤100*h) :
    SumOfRPowerful 3 ((3888*h)^5*m) := by
  obtain ⟨d,h1,h2,h3⟩ := hd 1 m hm (by simpa using hu)
  exact divisor h m d h1 (by simpa using h2) (by simpa using h3)

theorem entire_smooth (h : ℕ) (hh : 0<h)
    (hs : ∀ p : ℕ, p.Prime → p∣h → p≤100) :
    ∀ m : ℕ, 0<m → m≤100*h → SumOfRPowerful 3 ((3888*h)^5*m) :=
  entire (small_primes h hh hs)

#print axioms ladder
#print axioms scale
#print axioms piece
#print axioms basic
#print axioms divisor
#print axioms Dense.extend
#print axioms small_primes
#print axioms entire
#print axioms entire_smooth
end Erdos1107.Quotients

