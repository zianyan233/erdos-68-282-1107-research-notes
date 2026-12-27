import TorusExit
namespace E68.Spine
open E68.Coupled Finset Polynomial
noncomputable section
set_option maxHeartbeats 1400000

variable {K : ℕ}
abbrev Vec (K : ℕ) := Row (Key K)
def slot (j : Fin K) : Key K :=
  ⟨(⟨K,by omega⟩,⟨j.val,by omega⟩),Or.inr j.isLt⟩
@[simp] theorem slot_h (j : Fin K) : height (slot j)=K := rfl
@[simp] theorem slot_p (j : Fin K) : pos (slot j)=j.val := rfl

structure Stable (K : ℕ) (W : Vec K → Prop) : Prop where
  shut : ∀ {P}, W P → ∀ i, height i ≠ K → P i=0
  add : ∀ {P Q}, W P → W Q → W (P+Q)
  scale : ∀ (p : Poly) {P}, W P → W (p • P)
  sat : ∀ {p : Poly} {P}, p ≠ 0 → W (p • P) → W P
  nxt : ∀ {P}, W P → W (flow (bigSys K) P)

variable {W : Vec K → Prop} {P : Vec K}

theorem Stable.pass (h : Stable K W) (hp : W P) (m : ℕ) :
    W (passed (bigSys K) P m) := by
  induction m with
  | zero => exact hp
  | succ n ih => exact h.add (h.nxt ih) (h.scale _ ih)

theorem Stable.shift (h : Stable K W) (hp : W P)
    (hz : ∀ j, (P j).coeff 0=0) :
    ∃ Q, W Q ∧ P=(X:Poly) • Q := by
  choose Q hQ using fun j => X_dvd_iff.mpr (hz j)
  have he : P=(X:Poly) • Q := by funext j;exact hQ j
  exact ⟨Q,h.sat X_ne_zero (he ▸ hp),he⟩

theorem Stable.initial (h : Stable K W) (hp : W P) (hn : P ≠ 0) (hk : 0<K) :
    ∃ Q, W Q ∧ PowerSeries.coeff 0 (jet G Q) ≠ 0 := by
  let N := univ.sup (fun i => (P i).natDegree)
  have hd : ∀ i, (P i).natDegree ≤ N := fun i => le_sup
    (f:=fun t => (P t).natDegree) (mem_univ _)
  have hl : (live P N).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    change P i ≠ 0 at hi
    have hh : height i=K := by by_contra he;exact hi (h.shut hp i he)
    refine ⟨(i,(P i).natDegree),in_live.mpr ⟨hd i,hh.trans_ne hk.ne',?_⟩⟩
    rw [E68.Coupled.val,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi
  obtain ⟨n,_,hn'⟩ := jet_many hd hl 0
  clear hl
  by_contra! he
  have hh : ∀ j Q, W Q → PowerSeries.coeff j (jet G Q)=0 := by
    intro j
    induction j with
    | zero => exact he
    | succ j ih =>
      intro Q hQ
      obtain ⟨R,hR,heq⟩ := h.shift (h.pass hQ (K+1))
        (fun i => passed_zero _ _ i (Nat.lt_succ_of_le (pos_bound i)))
      have hv := passed_jet (solves_G K) Q (j+1) (K+1)
      rw [heq,jet_scale,Polynomial.coe_X,PowerSeries.coeff_succ_X_mul,ih R hR] at hv
      have hpos : ((j+1).ascFactorial (K+1):ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ascFactorial_pos j (K+1)).ne'
      exact (mul_eq_zero.mp hv.symm).resolve_left hpos
  exact hn' (hh n P hp)

theorem Stable.first (h : Stable K W) (hp : W P) (hn : P ≠ 0) (hk : 0<K) :
    ∃ Q, W Q ∧ (Q (slot ⟨0,hk⟩)).coeff 0 ≠ 0 := by
  obtain ⟨Q,hQ,hj⟩ := h.initial hp hn hk
  refine ⟨Q,hQ,?_⟩
  intro hz
  apply hj
  rw [jet,map_sum]
  apply sum_eq_zero
  intro i _
  by_cases hi : height i=K
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
        ←PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    by_cases h0 : pos i=0
    · rw [show i=slot ⟨0,hk⟩ from key_eq hi h0,hz,zero_mul]
    · have hs : height i≠0 := hi.trans_ne hk.ne'
      have ha := atom_base (pos_lt i hs)
      have hnz : (pos i:ℚ)≠0 := by exact_mod_cast h0
      rw [G,ite_eq_right hs,F_at,(mul_eq_zero.mp ha).resolve_left hnz,mul_zero]
  · simp [h.shut hQ i hi]

end
#print axioms Stable.shift
#print axioms Stable.initial
#print axioms Stable.first
end E68.Spine
