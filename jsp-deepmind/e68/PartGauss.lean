import PartFrob
import PartShapes

namespace E68.Part
open Finset Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem plane_gauss {p k n : ℕ} (hp : p.Prime) (hn : p^k ∣ n)
    {l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) (a b : ℤ) :
    (p:ℤ)^(k+1) ∣ plane l (p*n) a b - plane 1 n a b := by
  let s := shapes l (p*n)
  let t := shapes 1 n
  let h := fun I : Finset ℕ => ∀ i ∈ I,p ∣ i
  let f := fun I => sig a b I * (factnum I:ℤ)
  change (p:ℤ)^(k+1) ∣ (∑ I ∈ s, f I) - ∑ I ∈ t, f I
  have he : s.filter h = t.image (dil p) := (dil_image hp n hl hlp).symm
  rw [← sum_filter_add_sum_filter_not s h f,he,sum_image (dil_injective hp.pos).injOn,
    add_sub_right_comm,← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro I hi
    have hx : (∑ i : I,i.val) = n := by
      change (∑ i ∈ I.attach,i.val) = n
      rw [sum_attach I (fun i => i)]
      exact (mem_shapes.mp hi).1
    have hu := mult_cong hp (fun i : I => i.val) (hx ▸ hn : p^k ∣ ∑ i : I,i.val)
    rw [mult_sub (I:=I) (fun i => i),← mult_dil hp.pos I] at hu
    unfold f
    rw [sig_dil hp.pos,← mul_sub]
    exact dvd_mul_of_dvd_right hu _
  · apply dvd_sum
    intro I hi
    obtain ⟨hI,hnv⟩ := mem_filter.mp hi
    unfold h at hnv
    push Not at hnv
    obtain ⟨i,hi,hu⟩ := hnv
    have hx : (∑ j : I,j.val) = p*n := by
      change (∑ i ∈ I.attach,i.val) = p*n
      rw [sum_attach I (fun i => i)]
      exact (mem_shapes.mp hI).1
    have hm := mult_kill hp hn (fun i : I => i.val) hx (i:=⟨i,hi⟩) hu
    rw [mult_sub (I:=I) (fun i => i)] at hm
    exact dvd_mul_of_dvd_right hm _

theorem part_term {n : ℕ} (a b : ℤ) {I : Finset ℕ} (hi : I ∈ shapes 2 n) :
    (n.factorial:ℚ)*term a b I = (↑(sig a b I * factnum I:ℤ):ℚ) := by
  have he : (∏ i ∈ I,i.factorial) * factnum I = n.factorial := by
    rw [← (mem_shapes.mp hi).1]
    exact Nat.multinomial_spec I (fun i => i)
  rw [term,w,prod_div_distrib,prod_const_one,← he,sig]
  push_cast
  field_simp

theorem col_plane (a b : ℤ) (n : ℕ) :
    (n.factorial:ℚ)*col a b n = (plane 2 n a b:ℚ) := by
  rw [col_eq (le_refl n),plane,mul_sum,Int.cast_sum]
  exact sum_congr rfl fun _ hi => part_term a b hi

theorem gauss_diag {p k n : ℕ} (hp : p.Prime) (hn : p^k ∣ n) (hn' : 0 < n)
    (a b u : ℤ) (hu : ((p*n).factorial:ℚ)*diag a b (p*n) = u) :
    (p:ℤ)^(k+1) ∣ u - plane 1 n a b := by
  have ht : 0 < p*n := Nat.mul_pos hp.pos hn'
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have he : diag a b (p*n) = diag a b m + col a b (p*n) := by
    rw [hm,diag,sum_range_succ];rfl
  obtain ⟨z,hz⟩ := diag_integer m a b
  have hd : ((p*n).factorial:ℚ)*diag a b m = (↑((p:ℤ)*n*z):ℚ) := by
    rw [hm,Nat.factorial_succ,Nat.cast_mul,mul_assoc,hz]
    push_cast
    rw [← Nat.cast_succ,← hm,Nat.cast_mul]
  rw [he,mul_add,col_plane,hd] at hu
  have hu' : (p:ℤ)*n*z + plane 2 (p*n) a b = u := by exact_mod_cast hu
  rw [← hu',add_sub_assoc]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (plane_gauss hp hn (by decide) hp.two_le a b)
  rw [pow_succ']
  exact mul_dvd_mul_left _ (by exact_mod_cast hn)

end
#print axioms plane_gauss
#print axioms col_plane
#print axioms gauss_diag
end E68.Part
