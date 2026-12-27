import ContactReduction
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FunProp

/-! 同时指定 b 的实侧与任意有限剩余。 -/
namespace Erdos1107.Contact
open Filter Topology

def first (k b : ℚ) := ((k+1)*b-k*(k-1))*a k b-(b+1)^2*(b-k)
def lastGap (k b : ℚ) := f k b*(a k b)^2-(q k b)^3

structure Signs (k b : ℚ) : Prop where
  k0 : -1<k
  k1 : k<0
  b0 : -1<b
  b1 : b<k
  ap : 0<a k b
  qn : q k b<0
  lp : 0<L k b
  gn : G k b<0

lemma sign_interval {k : ℚ} (h : -1<k) (h' : k<0) :
    ∃ l : ℚ, l<k ∧ ∀ b : ℚ, l<b → b<k → Signs k b := by
  have ha : 0<a k k := by unfold a;linarith
  have he : first k k<0 := by
    rw [show first k k=2*k*a k k by unfold first;ring]
    exact mul_neg_of_neg_of_pos (by linarith) ha
  have hg : lastGap k k<0 := by
    rw [show lastGap k k = -(k^2)*(a k k)^2 by unfold lastGap f q;ring]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero h'.ne)) (by positivity)
  have hae : ∀ᶠ b in 𝓝 k, 0<a k b :=
    continuousAt_const.eventually_lt (show ContinuousAt (a k) k by unfold a;fun_prop) ha
  have hee : ∀ᶠ b in 𝓝 k, first k b<0 :=
    (show ContinuousAt (first k) k by unfold first a;fun_prop).eventually_lt continuousAt_const he
  have hge : ∀ᶠ b in 𝓝 k, lastGap k b<0 :=
    (show ContinuousAt (lastGap k) k by unfold lastGap f q a;fun_prop).eventually_lt
      continuousAt_const hg
  have hv : ∀ᶠ b in 𝓝 k, -1<b ∧ 0<a k b ∧ first k b<0 ∧ lastGap k b<0 :=
    (lt_mem_nhds h : ∀ᶠ b in 𝓝 k, -1<b).and (hae.and (hee.and hge))
  obtain ⟨l,hl,hl'⟩ := exists_Ioc_subset_of_mem_nhds hv (exists_lt k)
  refine ⟨l,hl,?_⟩
  intro b hbl hbk
  obtain ⟨hb,hab,heb,hgb⟩ := hl' (show b ∈ Set.Ioc l k from ⟨hbl,hbk.le⟩)
  refine ⟨h,h',hb,hbk,hab,mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hbk),?_,?_⟩
  · apply mul_pos (by norm_num : (0:ℚ)<3)
    rw [sub_pos,div_lt_iff₀ hab,←sub_pos,
      show e k b*a k b-(q k b)^2 = (b-k)*first k b by unfold first e q;ring]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hbk) heb
  · unfold G
    rw [sub_neg,lt_div_iff₀ (by positivity)]
    exact sub_neg.mp hgb

lemma find_b {k : ℚ} {n : ℕ} (hn : 0<n) (h : -1<k) (h' : k<0)
    (hk : Red n k 1) (v : ZMod n) : ∃ b, Signs k b ∧ Red n b v := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨l,hl,hs⟩ := sign_interval h h'
  let d := (1-v).val+n
  have hd : 0<d := by unfold d;omega
  obtain ⟨r,hr⟩ := exists_nat_gt ((d:ℚ)/(k-l))
  let R := 1+n*r
  have hp : 0<R := by unfold R;positivity
  have hr' : (r:ℚ)≤R := by exact_mod_cast (Nat.le_add_left_of_le (Nat.le_mul_of_pos_left r hn) : r≤R)
  have hlb : l<k-(d:ℚ)/R := by
    rw [lt_sub_comm,div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hl)).mp (hr.trans_le hr')
  refine ⟨_,hs _ hlb (sub_lt_self _ (by positivity)),?_⟩
  have er : (R:ZMod n)=1 := by simp [R]
  have ed : (d:ZMod n)=1-v := by simp [d]
  have hc : R.Coprime n := (ZMod.isUnit_iff_coprime _ _).mp (by rw [er];simp)
  have hh := hk.sub (Red.frac d R hp hc)
  rw [er,ed] at hh
  have ei : (1:ZMod n)⁻¹=1 := by simp
  simpa [ei] using hh

lemma small_z {k b : ℚ} (hs : Signs k b) {H Z : ℚ}
    (hz : 0<Z) (h : 2*Z≤H) :
    0<x b H (-Z) ∧ 0<y k b H (-Z) ∧ 0<a k b*H+q k b*(-Z) := by
  have hH : 0<H := by linarith
  have h0 := hs.k0
  have h1 := hs.k1
  have h2 := hs.b0
  have h3 := hs.b1
  refine ⟨?_,?_,add_pos (mul_pos hs.ap hH) (mul_pos_of_neg_of_neg hs.qn (by linarith))⟩
  · unfold x
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤H+Z by linarith),
      mul_pos (show 0<b+1 by linarith) (sq_pos_of_pos hz)]
  · unfold y
    have h4 : -1<k*(b+1-k) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤H+2*Z by linarith),
      mul_pos (show 0<k*(b+1-k)+1 by linarith) (sq_pos_of_pos hz),
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 hH) (neg_neg_of_pos hz)]

#print axioms sign_interval
#print axioms find_b
#print axioms small_z
end Erdos1107.Contact
