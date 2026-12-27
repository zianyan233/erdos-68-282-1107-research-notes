import OrbitStop

namespace E68.Orbit
open E68.Quad E68.Differences
noncomputable section
set_option maxHeartbeats 1000000

abbrev UnitRat := {b : ℚ // 0 ≤ b ∧ b < 1}

def atStop {i : ℕ} {v : ℤ} (hs : Stable i v) : UnitRat := by
  have hp : (0:ℚ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hv : (0:ℚ) ≤ v := by exact_mod_cast hs.1
  have hl : v < (i.factorial:ℤ) := hs.2.trans_le (by exact_mod_cast Nat.sub_le _ _)
  refine ⟨(v:ℚ)/i.factorial,div_nonneg hv hp.le,?_⟩
  rw [div_lt_iff₀ hp,one_mul];exact_mod_cast hl

def B {i : ℕ} (hi : 2 ≤ i) (x : ℤ) : UnitRat := atStop (stop hi x).choose_spec

theorem value {i : ℕ} (hi : 2 ≤ i) {x : ℤ} {t : ℕ} (ht : Stable (i+t) (walk i t x)) :
    (B hi x).val = (walk i t x:ℚ)/(i+t).factorial := by
  let u := (stop hi x).choose
  have hs : Stable (i+u) (walk i u x) := (stop hi x).choose_spec
  exact (stable_later hi hs (le_max_left u t)).2.symm.trans
    (stable_later hi ht (le_max_right u t)).2

theorem B_inj {i : ℕ} (hi : 2 ≤ i) : Function.Injective (B hi) := by
  intro x y he
  obtain ⟨s,hs⟩ := stop hi x
  obtain ⟨t,ht⟩ := stop hi y
  have hx := value hi (stable_later hi hs (le_max_left s t)).1
  have hy := value hi (stable_later hi ht (le_max_right s t)).1
  rw [he,hy] at hx
  have hp : (0:ℚ) < (i+max s t).factorial := by exact_mod_cast Nat.factorial_pos _
  have hh := (div_left_inj₀ hp.ne').mp hx
  exact (walk_perm hi (max s t)).1 (by exact_mod_cast hh.symm)

theorem scale_rat {i : ℕ} (b : UnitRat) (hi : b.val.den+1 ≤ i) :
    ∃ v : ℤ, Stable i v ∧ (v:ℚ)/i.factorial = b.val := by
  have hd : (0:ℚ) < b.val.den := by exact_mod_cast b.val.den_pos
  have he := (div_eq_iff hd.ne').mp (Rat.num_div_den b.val)
  have h0 : 0 ≤ b.val.num := by
    have h : (0:ℚ) ≤ b.val.num := he.symm ▸ mul_nonneg b.property.1 hd.le
    exact_mod_cast h
  have h1 : b.val.num < (b.val.den:ℤ) := by
    have h : (b.val.num:ℚ) < b.val.den := he.symm ▸ mul_lt_of_lt_one_left hd b.property.2
    exact_mod_cast h
  obtain ⟨u,hu⟩ := Nat.dvd_factorial b.val.den_pos (by omega : b.val.den ≤ i-1)
  have hp : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ Nat.factorial_pos (i-1))
  have ht : 2 ≤ i*u := by have := b.val.den_pos;nlinarith
  have hf : i.factorial = b.val.den*(i*u) := by
    calc
      _ = i*(i-1).factorial := by
        rw [← Nat.succ_pred_eq_of_pos (show 0 < i by omega), Nat.factorial_succ]
        simp
      _ = _ := by rw [hu];ring
  let v := b.val.num*(↑(i*u:ℕ):ℤ)
  have ha : 0 ≤ v := mul_nonneg h0 (by positivity)
  have hb : v + 2 ≤ i.factorial := by
    have hs : (2:ℤ) ≤ ↑(i*u:ℕ) := by exact_mod_cast ht
    have hle := mul_le_mul_of_nonneg_right (by omega : b.val.num+1 ≤ (b.val.den:ℤ)) (by omega : (0:ℤ) ≤ ↑(i*u:ℕ))
    rw [hf,Nat.cast_mul b.val.den]
    unfold v
    linarith only [hle,hs]
  have hx : d i+1 = i.factorial := Nat.sub_add_cancel (Nat.factorial_pos i)
  refine ⟨v,⟨ha,by omega⟩,?_⟩
  have hh : (0:ℚ) < i.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_eq_iff hh.ne',hf,Nat.cast_mul b.val.den]
  unfold v
  rw [Int.cast_mul,Int.cast_natCast,he,mul_assoc]

theorem B_surj {i : ℕ} (hi : 2 ≤ i) : Function.Surjective (B hi) := by
  intro b
  let t := b.val.den+1
  obtain ⟨v,hv,hb⟩ := scale_rat b (by unfold t;omega : b.val.den+1 ≤ i+t)
  obtain ⟨x,rfl⟩ := (walk_perm hi t).2 v
  exact ⟨x,Subtype.ext ((value hi hv).trans hb)⟩

theorem rational_bijection {i : ℕ} (hi : 2 ≤ i) : Function.Bijective (B hi) :=
  ⟨B_inj hi,B_surj hi⟩

end
#print axioms value
#print axioms scale_rat
#print axioms rational_bijection
end E68.Orbit
