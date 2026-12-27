import SlideBound
import FrameOriginal
namespace E68.Slide
open E68.Coupled E68.Differences Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {K n r H J L : ℕ}

def baseKey (i : Fin K) : Key K := ⟨(i.succ,0), Or.inr (Nat.succ_pos _)⟩

theorem baseKey_ne (i : Fin K) : baseKey i ≠ root K :=
  fun h => Nat.succ_ne_zero i.val (congrArg height h)

theorem key_inj : Function.Injective (@baseKey K) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrArg height h))

def lump (K : ℕ) (t b : ℤ) (a : Key K) : ℤ :=
  (if a = root K then t else 0) + if a ∈ univ.image baseKey then b else 0

theorem lump_ne (hk : 0 < K) (t : ℤ) {b : ℤ} (hb : b ≠ 0) : lump K t b ≠ 0 := by
  intro h
  let i : Fin K := ⟨0,hk⟩
  have ht := congrFun h (baseKey i)
  have hi : baseKey i ∈ univ.image baseKey := mem_image_of_mem _ (mem_univ _)
  exact hb (by simpa [lump,baseKey_ne,hi] using ht)

theorem lump_small (t b : ℤ) (a : Key K) (ha : a ≠ root K) :
    |(lump K t b a:ℝ)| ≤ |(b:ℝ)| := by
  unfold lump
  rw [ite_eq_right ha,zero_add]
  split <;> simp

theorem lump_pair (K n : ℕ) (t b : ℤ) :
    Pair (grid (fun _ => n)) (lump K t b) =
      (t:ℝ) + b*(n.factorial:ℝ)*(∑ i ∈ range K, Frame.I (i+1) 0) := by
  let x : Key K → ℝ := grid (fun _ => n)
  have he : (∑ a, (↑(if a = root K then t else 0:ℤ):ℝ)*x a) = t := by
    rw [sum_eq_single_of_mem (root K) (mem_univ _)]
    · simp [x,grid_root]
    · intro a _ ha; simp [ha]
  simp only [Pair,lump,Int.cast_add,add_mul,sum_add_distrib]
  rw [he]
  congr 1
  simp only [apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,ite_mul,zero_mul,
    ←sum_filter,filter_mem_eq_inter,univ_inter,sum_image key_inj.injOn]
  rw [←Fin.sum_univ_eq_sum_range (fun i => Frame.I (i+1) 0),mul_sum]
  apply sum_congr rfl
  intro i _
  have hh : height (baseKey i) = i.val+1 := rfl
  have hp : pos (baseKey i) = 0 := rfl
  rw [grid,N,hh,hp,ite_eq_right (Nat.succ_ne_zero _),mul_assoc]

theorem integer_grid {q : ℚ} (h : q.den ≤ n) :
    ∃ t : ℤ, (n.factorial:ℝ)*(q:ℝ) = t := by
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos h
  refine ⟨k*q.num,?_⟩
  rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (k:ℝ),mul_assoc,E68.Transfer.clear]

theorem residual {q : ℚ} (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    (hn : q.den ≤ n) (ha : Allow K n r H J L) {b : ℤ} (hb : b ≠ 0) (z : ℤ) :
    bound K n r H J L |(b:ℝ)| |(b:ℝ)*n.factorial*resid 1 K - z| := by
  obtain ⟨t,ht⟩ := integer_grid hn
  rw [hq,Frame.series K,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at ht
  let v : ℤ := b*t + 2*K*b*n.factorial - z
  have hf : Fits (fun _ => n) K n := fun _ _ => le_rfl
  have H1 := joint_grid hf ha (lump_ne ha.layers v (neg_ne_zero.mpr hb)) (lump_small v (-b))
  rw [lump_pair,Int.cast_neg,abs_neg] at H1
  have he : (v:ℝ) + -(b:ℝ)*n.factorial*(∑ i ∈ range K, Frame.I (i+1) 0) =
      b*(n.factorial:ℝ)*resid 1 K - z := by
    simp only [v,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,←ht]
    ring
  rwa [he] at H1

#print axioms lump_pair
#print axioms integer_grid
#print axioms residual
end
end E68.Slide
