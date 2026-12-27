import RippleClose

namespace E68.Ripple
open E68.Orbit E68.Quad E68.Differences
noncomputable section
set_option maxHeartbeats 950000
variable {n K D h R : ℕ}

def Period (n K D : ℕ) := ∀ j < K, d (n+j) ∣ D

theorem periodic {x y : ℕ} (hD : Period n K D) (hxy : x ≡ y [MOD D]) (i : Fin K) :
    phase n x i.val = phase n y i.val := by
  have aux : ∀ j ≤ i.val, go n x j ≡ go n y j [MOD D] := by
    intro j hj
    induction j with
    | zero => exact hxy
    | succ j ih =>
      have he := ih (by omega)
      have hm : go n x j % d (n+j) = go n y j % d (n+j) :=
        he.of_dvd (hD j (by omega))
      rw [go,go,tick,tick,hm]
      exact he.add_right _
  have hm : go n x i.val % d (n+i.val) = go n y i.val % d (n+i.val) :=
    (aux i.val le_rfl).of_dvd (hD _ i.isLt)
  rw [phase,phase,hm]

abbrev State (D K R : ℕ) := ZMod D × Tape K R

def start (n b h : ℕ) (v : State D K R) : ZMod D :=
  b + h*v.1 - ↑(loadTape n v.2)

def send (n b h : ℕ) (v : State D K R) : State D K R :=
  (start n b h v, wave n (start n b h v).val v.2)

variable [NeZero D] [NeZero R]

theorem send_bijective (n K R b : ℕ) [NeZero R] (hh : h.Coprime D) :
    Function.Bijective (send (K:=K) (D:=D) (R:=R) n b h) := by
  apply Function.Injective.bijective_of_finite
  intro v w he
  have h1 : start n b h v = start n b h w := congrArg Prod.fst he
  have h2 : wave n (start n b h v).val v.2 = wave n (start n b h w).val w.2 :=
    congrArg Prod.snd he
  rw [h1] at h2
  have hu := (wave_bijective _ _).1 h2
  apply Prod.ext _ hu
  rw [start,start,hu] at h1
  exact ((ZMod.isUnit_iff_coprime _ _).mpr hh).mul_left_cancel
    (add_left_cancel (sub_left_inj.mp h1))

theorem law (hn : 100 ≤ n) (hR : n ≤ R) (hD : Period n K D) (b : ℕ) (hh : h.Coprime D) :
    ∃ σ : Equiv.Perm (State D K R), ∀ v i,
      Near (phase n (b+h*v.1.val) (i : Fin K).val)
        (cell ((σ v).2 i.succ)) (11/(n:ℝ)) := by
  refine ⟨Equiv.ofBijective _ (send_bijective n K R b hh),?_⟩
  intro v i
  have hm : b+h*v.1.val ≡ shove n (start n b h v).val v.2 [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [shove,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_add,
      ZMod.natCast_zmod_val,start,sub_add_cancel]
  rw [periodic hD hm i]
  exact close hn hR _ _ i

#print axioms send_bijective
#print axioms law
end
end E68.Ripple
