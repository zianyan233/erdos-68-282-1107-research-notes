import SpineWitness
namespace E68.Spine
open E68.Coupled Finset Polynomial
noncomputable section
set_option maxHeartbeats 1900000
variable {K : ℕ} {W : Vec K → Prop} {P : Vec K}

def turn (s : ℕ) (Q : Vec K) := flow (bigSys K) Q + C (s:ℚ) • Q
theorem turn_zero (s : ℕ) (Q : Vec K) (j : Key K) :
    (turn s Q j).coeff 0=((s:ℚ)-pos j)*(Q j).coeff 0 := by
  rw [Spine.turn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coeff_add,coeff_C_mul,flow_zero]
  unfold bigSys;dsimp;ring

theorem Stable.turn (h : Stable K W) (hp : W P) (s : ℕ) :
    W (Spine.turn s P) := h.add (h.nxt hp) (h.scale _ hp)

theorem Stable.filter (h : Stable K W) (hp : W P) {i : Fin K}
    (hh : (P (slot i)).coeff 0 ≠ 0) (s : Finset ℕ) (hi : i.val∉s) :
    ∃ Q, W Q ∧ (Q (slot i)).coeff 0 ≠ 0 ∧ ∀ j, pos j∈s → (Q j).coeff 0=0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,hp,hh,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Q,hQ,h₁,h₂⟩ := ih (fun h' => hi (mem_insert_of_mem h'))
    refine ⟨Spine.turn a Q,h.turn hQ _,?_,?_⟩
    · rw [turn_zero,slot_p]
      have hv : a ≠ i.val := by intro he;exact hi (mem_insert.mpr (Or.inl he.symm))
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hv)) h₁
    · intro j hj
      rw [turn_zero]
      rcases mem_insert.mp hj with e|e
      · rw [e,sub_self,zero_mul]
      · rw [h₂ j e,mul_zero]

theorem Stable.pick (h : Stable K W) (hp : W P) {i : Fin K}
    (hh : (P (slot i)).coeff 0 ≠ 0) :
    ∃ Q, W Q ∧ (Q (slot i)).coeff 0 ≠ 0 ∧ ∀ j, j ≠ slot i → (Q j).coeff 0=0 := by
  obtain ⟨Q,hQ,h₁,h₂⟩ := h.filter hp hh ((range (K+1)).erase i.val) (notMem_erase _ _)
  refine ⟨Q,hQ,h₁,?_⟩
  intro j hj
  by_cases he : height j=K
  · exact h₂ j (mem_erase.mpr ⟨fun h' => hj (key_eq he h'),
      mem_range.mpr (Nat.lt_succ_of_le (pos_bound j))⟩)
  · rw [h.shut hQ j he,coeff_zero]

theorem Stable.rise (h : Stable K W) (hp : W P) {i : Fin K}
    (hh : (P (slot i)).coeff 0 ≠ 0) (hi : i.val+1<K) :
    ∃ Q, W Q ∧ (Q (slot ⟨i.val+1,hi⟩)).coeff 0 ≠ 0 := by
  obtain ⟨Q,hQ,h₁,h₂⟩ := h.pick hp hh
  obtain ⟨T,hT,h₃⟩ := h.shift (h.turn hQ i.val) (by
    intro j
    rw [turn_zero]
    by_cases hj : j=slot i
    · rw [hj,slot_p,sub_self,zero_mul]
    · rw [h₂ _ hj,mul_zero])
  let a : Fin K := ⟨i.val+1,hi⟩
  have hr : slot a = rot (slot i) := by
    apply key_eq
    · simp [rot_h]
    · simp [rot_p,hi,a]
  have hm : ((∑ j, Q j * C ((bigSys K).A j (slot a)) : Poly)).coeff 0 =
      (Q (slot i)).coeff 0 * (K:ℚ) := by
    rw [finsetSum_coeff,sum_eq_single_of_mem (slot i) (mem_univ _),coeff_mul_C]
    · simp [bigSys,hr]
    · intro j _ hj;rw [coeff_mul_C,h₂ j hj,zero_mul]
  have he := congrArg (fun p : Vec K => (p (slot a)).coeff 1) h₃
  rw [Spine.turn,Pi.add_apply,flow,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,coeff_add,
    coeff_sub,coeff_add,coeff_X_mul,coeff_X_mul,coeff_derivative,coeff_C_mul,coeff_C_mul,
    coeff_X_mul,hm] at he
  have he' : (T (slot a)).coeff 0 = (Q (slot i)).coeff 0 * (K:ℚ) := by
    simp only [bigSys,slot_p,a] at he
    push_cast at he
    linarith
  refine ⟨T,hT,?_⟩
  rw [he']
  exact mul_ne_zero h₁ (by exact_mod_cast (show K≠0 by omega))

end
#print axioms Stable.pick
#print axioms Stable.rise
end E68.Spine
