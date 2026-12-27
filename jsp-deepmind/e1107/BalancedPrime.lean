import BalancedContent
namespace Erdos1107.BalancedShape
open Nat

lemma prime_cap {S g n : ℕ} (hg : 0<g) (hgs : g≤S) (hn : S<n)
    (hp : n.Prime) (hd : S^3 ∣ 65536*g*n^3) : S≤256 := by
  have hcop := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (hg.trans_le hgs) hn)).symm.pow 3 3
  have hle := Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right hd)
  have h1 : S^2 ≤ 256^2 := by
    apply Nat.le_of_mul_le_mul_right _ (hg.trans_le hgs)
    calc
      _ = S^3 := by ring
      _ ≤ 65536*g := hle
      _ ≤ _ := Nat.mul_le_mul_left 65536 hgs
  nlinarith

theorem diagonal {x y z w a b c d g L : ℤ} (hg : 0<g)
    (h : ∀ t : ℤ, (x+a*t+g*t^2)^3+(y+b*t-g*t^2)^3+
      (z+c*t+g*t^2)^3+(w+d*t-g*t^2)^3 = x^3+y^3+z^3+w^3+L*t) :
    a+b+c+d=0 ∧ Shape (x+y+z+w) g (a+b-c-d) (a-b-c+d) (a-b+c-d)
      (x+y-z-w) (x-y-z+w) (x-y+z-w) L := by
  have h1 (t : ℤ) :
      F (x+y+z+w+(a+b+c+d)*t) (x+y-z-w+(a+b-c-d)*t) (x-y-z+w+(a-b-c+d)*t)
        (x-y+z-w+(a-b+c-d)*t+4*g*t^2) =
      F (x+y+z+w) (x+y-z-w) (x-y-z+w) (x-y+z-w)+16*L*t := by
    have ht := hadamard (x+a*t+g*t^2) (y+b*t-g*t^2) (z+c*t+g*t^2) (w+d*t-g*t^2)
    rw [h] at ht
    rw [hadamard,show 16*(x^3+y^3+z^3+w^3)+16*L*t=16*(x^3+y^3+z^3+w^3+L*t) by ring,←ht]
    congr 1 <;> ring
  have hc := constant hg h1
  refine ⟨hc,necessary hg ?_⟩
  intro t
  simpa only [hc,zero_mul,add_zero] using h1 t

lemma sum_cube (x y : ℕ) : x^3+y^3≤(x+y)^3 := by
  rw [show (x+y)^3=x^3+y^3+3*x*y*(x+y) by ring]
  omega

/-- 三个相邻非负点中取中点；第三个和第一个点之和只需上界。 -/
theorem no_prime {x y z w g : ℕ} {a b c d L : ℤ} (hg : 0<g) (hgs : g≤x+y+z+w)
    (h : ∀ t : ℤ, (↑x+a*t+↑g*t^2)^3+(↑y+b*t-↑g*t^2)^3+
      (↑z+c*t+↑g*t^2)^3+(↑w+d*t-↑g*t^2)^3 = (↑x:ℤ)^3+↑y^3+↑z^3+↑w^3+L*t)
    (hp : (x^3+y^3+z^3+w^3).Prime) : x^3+y^3+z^3+w^3 ≤ 256^3 := by
  let S := x+y+z+w
  let n := x^3+y^3+z^3+w^3
  by_cases hbig : S<n
  · have hq := (diagonal (by exact_mod_cast hg) h).2
    have hs : 0<S := hg.trans_le hgs
    have hd := content hq (by dsimp [S] at hs; exact_mod_cast hs) (by positivity)
    rw [hadamard,show ∀ v : ℤ, 16*(g:ℤ)*(16*v)^3=65536*g*v^3 by intro v; ring] at hd
    have hd' : S^3 ∣ 65536*g*n^3 := by
      dsimp [S,n]
      exact_mod_cast hd
    have hle : S ≤ 256 := prime_cap hg hgs hbig hp hd'
    exact le_trans (le_trans (Nat.add_le_add_right
      (le_trans (Nat.add_le_add_right (sum_cube x y) _) (sum_cube (x+y) z)) _) (sum_cube (x+y+z) w))
      (Nat.pow_le_pow_left hle 3)
  · dsimp [S,n] at hbig
    have small (k : ℕ) : k≤k^3 ∧ (k^3≤k → k≤1) := by
      have h2 : k≤k^2 := by nlinarith
      have h3 : k^2≤k^3 := by nlinarith [Nat.mul_le_mul_left k h2]
      exact ⟨by omega, by intro hl; nlinarith⟩
    have hx := small x
    have hy := small y
    have hz := small z
    have hw := small w
    omega

#print axioms prime_cap
#print axioms diagonal
#print axioms no_prime
end Erdos1107.BalancedShape
