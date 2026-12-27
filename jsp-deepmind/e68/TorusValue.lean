import TorusHeight
import SailTail
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail E68.Slide E68.Differences E68.Bridge Finset
noncomputable section
set_option maxHeartbeats 1600000

def loc (n a t : ℕ) := a*(n+(t+1))-n
theorem loc_eq {a : ℕ} (ha : 0 < a) (n t : ℕ) :
    n+loc n a t=a*(n+(t+1)) := by
  unfold loc
  exact Nat.add_sub_of_le (le_trans (by omega : n ≤ n+(t+1))
    (Nat.le_mul_of_pos_left _ ha))
theorem loc_inj {a : ℕ} (ha : 0<a) (n : ℕ) :
    Function.Injective (loc n a) := by
  intro i j he
  have h := loc_eq ha n i
  rw [he,loc_eq ha] at h
  have := Nat.eq_of_mul_eq_mul_left ha h
  omega
theorem read_g {a : ℕ} (ha : 0<a) (n : ℕ) :
    Reads (G n a 0) (n.factorial*layer a n) := by
  apply (loc_inj ha n).hasSum_iff _ |>.mp
  · apply ((sum_layer ha n).hasSum.mul_left (n.factorial:ℝ)).congr_fun
    intro t
    have hu := Nat.mul_lt_mul_of_pos_left (show n<n+(t+1) by omega) ha
    rw [Function.comp_apply,show PowerSeries.coeff (loc n a t) (G n a 0)=_ from
      at_G n a 0 _,term,loc_eq ha,add_zero,ite_eq_left hu,
      atom_plain ha (m:=n+(t+1)) (by omega)]
    simp
  · intro t ht
    rw [show PowerSeries.coeff t (G n a 0)=_ from at_G n a 0 t,term]
    split
    · rename_i hh
      have he : ¬ a ∣ n+t+0 := by
        rintro ⟨b,hb⟩
        have hm : n<b := by
          by_contra! h
          have := Nat.mul_le_mul_left a h
          omega
        apply ht
        refine ⟨b-n-1,?_⟩
        have hf := loc_eq ha n (b-n-1)
        rw [show n+(b-n-1+1)=b by omega] at hf
        omega
      rw [atom,ite_eq_right he,mul_zero,Rat.cast_zero]
    · exact Rat.cast_zero

theorem read_copy (n : ℕ) {f : Series} {x : ℝ} (hf : Reads f x) :
    Reads (P n 1 * f) ((n.factorial:ℝ)⁻¹ * x) := by
  have hh := (hf.scale (Polynomial.C ((n.factorial:ℚ)⁻¹))).move n
  rw [Polynomial.coe_C,Polynomial.eval_C,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [P,one_mul,pow_one,mul_assoc]
  exact hh

def block (n K : ℕ) : Series := ∑ a ∈ range K, G n (a+1) 0
def value (n K : ℕ) : ℝ := n.factorial*∑ a ∈ range K, layer (a+1) n
def copyVal (n K : ℕ) : ℝ := value n K-(n.factorial:ℝ)⁻¹*value n K

theorem read_block (n K : ℕ) : Reads (block n K) (value n K) := by
  unfold block value Reads
  rw [mul_sum]
  have he := fun i : ℕ => read_g (Nat.succ_pos i) n
  unfold Reads at he
  apply (hasSum_sum (s:=range K) (fun i _ => he i)).congr_fun
  intro j;rw [map_sum,Rat.cast_sum]

theorem read_c (n K : ℕ) :
    Reads (block n K - P n 1 * block n K) (copyVal n K) :=
  rsub (read_block n K) (read_copy n (read_block n K))

theorem tail_bound {n : ℕ} (hn : 1≤n) (K : ℕ) :
    0 < (n.factorial:ℝ)*resid n 0 - value n K ∧
      (n.factorial:ℝ)*resid n 0 - value n K ≤ 4/(n.factorial:ℝ)^K := by
  rw [res_split hn K,value,mul_add,add_sub_cancel_left]
  refine ⟨mul_pos (by positivity) (res_le hn K).1,?_⟩
  apply (mul_le_mul_of_nonneg_left (scaled_res hn K).2 (by positivity : (0:ℝ)≤n.factorial)).trans
  rw [le_div_iff₀ (by positivity)]
  have hr : r (K+1) n ≤ 2 := by
    have hp : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
    have ht := (r_bound (Nat.succ_pos K) n).trans (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (by positivity) hp (n:=K+1)) (by norm_num))
    linarith
  rw [r_eq (Nat.succ_pos K),pow_succ] at hr
  linarith

theorem true_cut {n : ℕ} (hn : 1≤n) (K : ℕ) :
    0 ≤ E68.Quad.c n - copyVal n K ∧
      E68.Quad.c n - copyVal n K ≤ 4/(n.factorial:ℝ)^K := by
  let y := (n.factorial:ℝ)*resid n 0 - value n K
  have ha : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have ht : 0 ≤ 1-(n.factorial:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha)
  have hs : E68.Quad.c n-copyVal n K=(1-(n.factorial:ℝ)⁻¹)*y := by
    unfold E68.Quad.c copyVal y
    field_simp
  rw [hs]
  have hp : 0 < y := (tail_bound hn K).1
  refine ⟨mul_nonneg ht hp.le,(mul_le_of_le_one_left hp.le ?_).trans (tail_bound hn K).2⟩
  exact sub_le_self _ (by positivity)

theorem forced_cut {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n : ℕ} (hn : 2≤n) (K : ℕ) :
    ∃ x : ℤ, let y := q.den * E68.Transfer.stripped n
             0 ≤ (x:ℝ)-(y:ℝ)*copyVal n K ∧
             (x:ℝ)-(y:ℝ)*copyVal n K ≤ y*(4/(n.factorial:ℝ)^K) := by
  obtain ⟨x,hx⟩ := E68.Transfer.c_integer hq hn
  refine ⟨x,?_⟩
  dsimp only
  rw [←hx,←mul_sub]
  have he := true_cut (show 1≤n by omega) K
  exact ⟨mul_nonneg (by positivity) he.1,mul_le_mul_of_nonneg_left he.2 (by positivity)⟩

end
#print axioms read_g
#print axioms read_c
#print axioms tail_bound
#print axioms forced_cut
end E68.Torus
