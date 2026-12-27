import NormBound

namespace E68.Normalize
open Polynomial
set_option maxHeartbeats 1400000

theorem room {D H c T t : ℕ} (ht : 0 < t) (hT : 0 < T) (hH : H ≤ D)
    (h : D+H+1 < c*(D-H+1)) :
    let N := (5*T)^(c*t)
    (2*(2*N*T^t)+1)^(D+H+1) < N ^ (D+1) * N ^ (D+1) := by
  let N := (5*T)^(c*t)
  change (2*(2*N*T^t)+1)^(D+H+1) < N ^ (D+1) * N ^ (D+1)
  have hn : 0 < N := by dsimp only [N];positivity
  have hm : 0 < N*T^t := by positivity
  have he : 2*(2*N*T^t)+1 ≤ (5*T)^((c+1)*t) := by
    rw [Nat.add_mul,one_mul,pow_add,show (5*T)^(c*t) = N from rfl,mul_pow]
    calc
      _ ≤ N * (5 * T ^ t) := by nlinarith only [hm]
      _ ≤ _ := by gcongr;exact Nat.le_self_pow (by omega) _
  refine (Nat.pow_le_pow_left he _).trans_lt ?_
  dsimp only [N]
  rw [← pow_mul, ← pow_add,← pow_mul]
  apply Nat.pow_lt_pow_right (by omega)
  have hc := Nat.mul_lt_mul_of_pos_right h ht
  have hde : D-H+1+H = D+1 := by omega
  nlinarith only [hc,congrArg (fun z : ℕ => c*t*z) hde]

def threshold (μ c T : ℕ) (L : ℤ) := 8 * (5*(T:ℤ)) ^ c * (T * 4 ^ (μ+1) * L ^ 3)

theorem absorb {s E : ℤ} {M t H B : ℕ} (he : 1 ≤ E) (ht : 0 < t)
    (hs : E ^ M < s) (h : t ≤ M * (H-B)) :
    E ^ t * s ^ B < s ^ H := by
  have hb : B < H := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn,mul_zero] at h;omega
  have hs0 : 0 < s := (show 0 < E^M by have : 0 < E := (by omega);positivity).trans hs
  calc
    _ ≤ E ^ (M * (H-B)) * s ^ B := by gcongr
    _ = (E ^ M) ^ (H-B) * s ^ B := by rw [pow_mul]
    _ < s ^ (H-B) * s ^ B := by
      have he0 : 0 ≤ E := by omega
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs (by positivity) (by omega)) (by positivity)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hb.le]

theorem separation {U V : ℤ[X]} {μ D H T t B c M : ℕ} {s L a b : ℤ}
    (h0 : U.coeff 0 = 0) (h1 : V.coeff 0 ≠ 0)
    (hdu : U.natDegree = μ) (hdv : V.natDegree = μ) (hμ : 0 < μ)
    (hU : len U ≤ T) (hV : len V ≤ T) (hT : 0 < T)
    (hL : 1 ≤ L) (hs : threshold μ c T L ^ M < s)
    (hu : |U.eval s| ≤ L * s ^ μ) (hv : |V.eval s| ≤ L * s ^ μ)
    (hlu : s ^ μ ≤ L * |U.eval s|) (hlv : s ^ μ ≤ L * |V.eval s|)
    (ht : D < t) (hH : H ≤ D)
    (hc : D+H+1 < c*(D-H+1)) (hg : t ≤ M * (H-(B+2*μ*(2*μ+D-H))))
    (hb : b ≠ 0) (hB : |b| ≤ s ^ B) :
    s ^ B * |V.eval s| ^ t < s ^ (D+H) * |a * V.eval s ^ t - b * U.eval s ^ t| := by
  by_contra! ha
  have ht0 : 0 < t := by omega
  have hL0 : 0 < L := by omega
  have hE : 1 ≤ threshold μ c T L := by
    have : 0 < threshold μ c T L := by rw [threshold];positivity
    omega
  have hs1 : 1 ≤ s := (one_le_pow₀ hE).trans hs.le
  have hH' : H < t*μ := lt_of_lt_of_le (by omega : H < t)
    (Nat.le_mul_of_pos_right _ hμ)
  have hupp := power_bound h0 h1 hdu hdv hU hV hs1 hL hu hv hlu hlv ht hH'
    (room ht0 hT hH hc) hb hB ha
  apply (not_le.mpr (absorb hE ht0 hs hg))
  refine hupp.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by have : 0 < s := (by omega);positivity)
  conv => rhs; rw [threshold,mul_pow,mul_pow,← pow_mul]
  push_cast
  have h8 : (8:ℤ) ≤ 8^t := le_self_pow₀ (by decide) ht0.ne'
  gcongr

#print axioms room
#print axioms separation
end E68.Normalize
