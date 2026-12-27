import Local
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! AH：共用除数的有限桥梁。没有把计数下界或解析估计当作公理。 -/
namespace Erdos1107.Moving
open Finset

/-- 保留 r 个长项的同一个 d^r 倍数，再加一个固定系数的 r 次幂。 -/
theorem realize {r n A d x : ℕ} {s : List ℕ}
    (ha : Nat.Full r A) (hs : s.length ≤ r) (hf : ∀ y ∈ s, Nat.Full r y)
    (eq : A*x^r + d^r*s.sum = n) : SumOfRPowerful r n := by
  have h (s : List ℕ) : (s.map (fun y => d^r*y)).sum = d^r*s.sum := by
    induction s with
    | nil => simp
    | cons _ _ ih => simp [ih,mul_add]
  refine ⟨A*x^r :: s.map (fun y => d^r*y), by simpa using hs, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact full_mul ha (full_pow x r)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact full_mul (full_pow d r) (hf y hy)
  · simpa only [List.sum_cons,h] using eq

/-- d 与 l 互素，则两个商相同的条件正是一条交叉等式。 -/
theorem common {d l r a b : ℕ} (hd : 0 < d) (hl : 0 < l) (hc : d.Coprime l) :
    l^r*a = d^r*b ↔ ∃! m : ℕ, a=d^r*m ∧ b=l^r*m := by
  constructor
  · intro h
    have h1 : d^r ∣ l^r*a := by rw [h]; exact dvd_mul_right _ _
    obtain ⟨m,hm⟩ := (hc.pow r r).dvd_of_dvd_mul_left h1
    have hb : b = l^r*m := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd)
      rw [← h,hm]
      ring
    refine ⟨m,⟨hm,hb⟩,?_⟩
    exact fun k hk => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hl) (hk.2.symm.trans hb)
  · rintro ⟨m,⟨rfl,rfl⟩,_⟩
    ring

/-- 分别提升的每一对张号只出现一次；可取任意复权。 -/
theorem sheets {d l : ℕ} [NeZero d] [NeZero l] (hc : d.Coprime l) (r : ℕ)
    {R : Type*} [CommSemiring R] (F : ZMod (d^r) → R) (G : ZMod (l^r) → R) :
    (∑ z : ZMod (d^r*l^r), F (z.val : ZMod (d^r)) * G (z.val : ZMod (l^r))) =
       (∑ x, F x) * ∑ y, G y := by
  let e := ZMod.chineseRemainder (hc.pow r r)
  have he (z : ZMod (d^r*l^r)) :
      e z = ((z.val : ZMod (d^r)), (z.val : ZMod (l^r))) := by
    simpa only [map_natCast, ZMod.natCast_zmod_val] using
      (show e ((z.val : ℕ) : ZMod (d^r*l^r)) =
       ((z.val : ZMod (d^r)), (z.val : ZMod (l^r))) from by rw [map_natCast]; rfl)
  rw [Fintype.sum_equiv e.toEquiv _ (fun z => F z.1 * G z.2)
       (fun z => by change _ = F (e z).1 * G (e z).2; rw [he])]
  rw [Fintype.sum_prod_type]
  rw [sum_mul]
  simp only [mul_sum]

/-- r=k+s+2。在二阶导数的主系数中，被位移制造的幂全部相消。 -/
theorem ratio {b u : ℝ} (hb : b ≠ 0) (hu : u ≠ 0) (s k : ℕ) :
    (1/b)*(u⁻¹)^s*(b*u^(s+k+1))^(k+2) =
     (b*u^(s+k+2))^(k+1) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      show (s+k+1)*(k+2)=s+(s+k+2)*(k+1) by ring, pow_add u s, inv_pow,
      show k+2=k+1+1 by rfl, pow_succ b (k+1)]
  field_simp

/-- G^r=b z^r+c，u=z/G。只要两尺度不同 (c≠0)，主曲率就不退化。 -/
theorem curvature {b z g c : ℝ} (hb : 0 < b) (hz : 0 < z) (hg : 0 < g)
    (hc : c ≠ 0) (s k : ℕ) (he : g^(s+k+2) = b*z^(s+k+2)+c) :
    1-(1/b)*((z/g)⁻¹)^s*(b*(z/g)^(s+k+1))^(k+2) ≠ 0 := by
  rw [ratio hb.ne' (by positivity)]
  intro h
  have hx : b*(z/g)^(s+k+2)=1 := by
    apply (pow_left_inj₀ (by positivity) zero_le_one (Nat.succ_ne_zero k)).mp
    rw [one_pow, (sub_eq_zero.mp h).symm]
  rw [div_pow, ← mul_div_assoc] at hx
  have eq := (div_eq_one_iff_eq (by positivity)).mp hx
  exact hc (add_eq_left.mp (he.symm.trans eq.symm))

#print axioms realize
#print axioms common
#print axioms sheets
#print axioms ratio
#print axioms curvature
end Erdos1107.Moving
