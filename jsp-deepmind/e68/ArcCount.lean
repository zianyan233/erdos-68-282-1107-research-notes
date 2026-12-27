import ArcSquare
namespace E68.Arc
open Finset
noncomputable section
set_option maxHeartbeats 1300000

def boxes (a P J : ℕ) := (range P).filter fun x =>
  ∃ r ∈ range (P*J+1), (x+P)^2 ∣ a+r

theorem hits {P H k d B R J a : ℕ}
    (hd : 0 < d) (hH : 4*rate d k ≤ H) (hp : H ≤ P)
    (hk : k*H ≤ P) (hr : 0 < R) (he : 2^k*((J:ℝ)/P) < 1)
    (hu : (a:ℝ) * ((H*(2+k):ℕ):ℝ)^k / (P:ℝ)^(2+k) + 2^k*((J:ℝ)/P) < B)
    (hl : 2*(2^k*((J:ℝ)/P)) < R * (a:ℝ) / (↑(3*P:ℕ):ℝ)^(3+k))
    (hb : rate d k * (B*R) ≤ P) :
    d*(boxes a P J).card ≤ P := by
  have hp' : 0 < P := by have := above d k;omega
  apply square (by positivity) hd hH hp hk hr he hu hl hb (filter_subset _ _)
  intro x hx
  obtain ⟨r,hr',z,hz⟩ := (mem_filter.mp hx).2
  apply jump hp'
  have h1 := mem_range.mp hr'
  exact ⟨z,by omega,by omega⟩

#print axioms hits
end
end E68.Arc
