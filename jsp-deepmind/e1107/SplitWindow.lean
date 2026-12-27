import SplitGrid
/-! 线性窗中精确求出第四项根及前三项的参数。 -/
namespace Erdos1107.Split
open Nat

variable {A R H u p d l h : ℕ}

theorem Grid.shift (g : Grid A R H u d l h) (hA : 0<A) (hu : 0<u)
    (hc : 10^70 * R^6 * H * d^36 ≤ A*u^3) :
    ∃ t, 0 < t ∧ u=t+W*l*h^5 ∧ 99*u ≤ 100*t := by
  have hs : 100 * (W*l*h^5) ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<A*u^2)
    calc
      _ = 100*W*((A*l*u^2)*h^5) := by ring
      _ ≤ 100*W*((1300010000*R*H*d^11)*(1001000*R*d^5)^5) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul g.upper (Nat.pow_le_pow_left g.large _))
      _ = (100*W*1300010000*1001000^5)*R^6*H*d^36 := by ring
      _ ≤ 10^70*R^6*H*d^36 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
      _ ≤ A*u^3 := hc
      _ = _ := by ring
  exact ⟨u-W*l*h^5,by omega,by omega,by omega⟩

def T (u t : ℕ) := u^2+u*t+t^2

theorem Grid.bounds (g : Grid A R H u d l h) {t : ℕ}
    (ht : u=t+W*l*h^5) (he : 99*u ≤ 100*t) :
    3804*d^5*(H*(d*h)) ≤ A*l*T u t ∧ A*l*T u t ≤ 4020*d^5*(H*(d*h)) := by
  have htu : t≤u := by omega
  have huv := Nat.mul_le_mul_left u he
  have htt := Nat.pow_le_pow_left he 2
  have hlo : 296*u^2 ≤ 100*T u t := by
    unfold T; nlinarith only [huv,htt,Nat.zero_le (u^2)]
  have hhi : T u t ≤ 3*u^2 := by
    unfold T
    nlinarith only [Nat.mul_le_mul_left u htu,Nat.pow_le_pow_left htu 2]
  have h1 := Nat.mul_le_mul_left (A*l) hlo
  have h2 := Nat.mul_le_mul_left (A*l) hhi
  have h3 := Nat.mul_le_mul_left (H*d^6) g.small
  have h4 := Nat.mul_le_mul_left (H*d^6) g.large
  constructor
  · nlinarith only [h1,h4,g.lower,Nat.zero_le (R*H*d^11)]
  · nlinarith only [h2,h3,g.upper,Nat.zero_le (R*H*d^11)]

theorem Grid.congr (g : Grid A R H u d l h)
    (hd : d.Coprime 30) {t : ℕ} (ht : u=t+W*l*h^5) :
    A*l*T u t ≡ 3*d^5*(980*(H*(d*h))) [MOD 2160*d^5] := by
  have hw : 2160 ∣ W*l*h^5 := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 2160 ∣ W) _) _
  have ht' : t ≡ u [MOD 2160] := by
    rw [ht]
    simpa only [add_zero] using ((modEq_zero_iff_dvd.mpr hw).add_left t).symm
  have h1 : T u t ≡ 3*u^2 [MOD 2160] := by
    rw [show 3*u^2 = u^2+u*u+u^2 by ring]
    exact ((ht'.mul_left u).add_left (u^2)).add (ht'.pow 2)
  have hf : 2160 ∣ 30^4 := by decide
  apply (modEq_and_modEq_iff_modEq_mul
    (show (2160:ℕ).Coprime (d^5) from ((hd.symm.pow_left 4).of_dvd_left hf).pow_right 5)).mp
  constructor
  · apply (h1.mul_left (A*l)).trans
    have hh := g.one.of_dvd (dvd_mul_right 720 R)
    have h2 : A*l*u^2 ≡ 980*H*d^6*h [MOD 720] :=
      g.left.trans (by simpa only [mul_one] using (hh.mul_left (980*H*d^6)).symm)
    rw [show A*l*(3*u^2) = 3*(A*l*u^2) by ring,
        show 3*d^5*(980*(H*(d*h)))=3*(980*H*d^6*h) by ring]
    exact h2.mul_left' 3
  · exact (modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (g.branch t ht) _)).trans
      (modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).symm

theorem Grid.tail (g : Grid A R H u d l h) {t : ℕ} (ht : u=t+W*l*h^5) : R ∣ t := by
  have e : W*l*h^5 ≡ u [MOD R] := by
    simpa only [one_pow,mul_one] using (g.right.mul ((g.one.of_dvd (dvd_mul_left _ _)).pow 5))
  have h1 : t + W*l*h^5 ≡ 0 + W*l*h^5 [MOD R] := by rw [← ht,zero_add]; exact e.symm
  exact modEq_zero_iff_dvd.mp (ModEq.add_right_cancel' _ h1)

theorem Grid.linear (g : Grid A R H u d l h) (hd : d.Coprime 30) (hd' : 0<d)
    {t : ℕ} (ht : u=t+W*l*h^5) (he : 99*u ≤ 100*t) :
    ∃ v, 2*(H*(d*h)) ≤ 5*v ∧ 2*v ≤ H*(d*h) ∧
      A*l*T u t = 3*d^5*(980*(H*(d*h))+720*v) := by
  obtain ⟨hlo,hhi⟩ := g.bounds ht he
  have hh : 3*d^5*(980*(H*(d*h))) ≤ A*l*T u t := by
    nlinarith only [hlo,Nat.zero_le (d^5*(H*(d*h)))]
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' hh).mp (g.congr hd ht).symm
  have eq : A*l*T u t = 3*d^5*(980*(H*(d*h))+720*v) := by
    rw [show 3*d^5*(980*(H*(d*h))+720*v) =
      3*d^5*(980*(H*(d*h)))+2160*d^5*v by ring]
    omega
  rw [eq] at hlo hhi
  refine ⟨v,Nat.le_of_mul_le_mul_left ?_ (by positivity : 0<d^5),
    Nat.le_of_mul_le_mul_left ?_ (by positivity : 0<d^5),eq⟩
  · nlinarith only [hlo]
  · nlinarith only [hhi]

#print axioms Grid.shift
#print axioms Grid.bounds
#print axioms Grid.congr
#print axioms Grid.tail
#print axioms Grid.linear
end Erdos1107.Split
