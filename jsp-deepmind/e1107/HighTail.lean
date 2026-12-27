import Triple
namespace Erdos1107.Three
open Nat
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Good (c d : ℕ) : Prop := c%9 ≠ 0 ∧ (¬ 6 ∣ d ∨ (c%9 ≠ 1 ∧ c%9 ≠ 8))
instance (c d : ℕ) : Decidable (Good c d) := by unfold Good; infer_instance

def Mixed (c d n q : ℕ) : Prop :=
  ∃ x y z t : ℕ, x^3+y^3+z^3+c*t^d ≡ n [MOD q]

private lemma reduce (x : ℕ) {d : ℕ} (hd : 3≤d) :
    x^d ≡ x^((d-3)%6+3) [MOD 9] := by
  have ha : ∀ a : Fin 9, a.val^9 ≡ a.val^3 [MOD 9] := by decide
  have he := (((mod_modEq x 9).pow 9).symm.trans
    (ha ⟨_,mod_lt x (by decide)⟩)).trans ((mod_modEq x 9).pow 3)
  have e (j k : ℕ) : x^(6*j+k+3) ≡ x^(k+3) [MOD 9] := by
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      rw [show 6*(j+1)+k+3=6*j+k+9 by omega,pow_add _ _ 9]
      exact (he.mul_left _).trans (by rwa [← pow_add])
  convert e ((d-3)/6) ((d-3)%6) using 1
  rw [show 6*((d-3)/6)+(d-3)%6+3=d by omega]

private lemma good_reduce {c d : ℕ} (hd : 3≤d) :
    Good (c%9) ((d-3)%6+3) ↔ Good c d := by
  unfold Good
  rw [Nat.mod_mod]
  omega

private lemma menu :
    ∀ c : Fin 9, ∀ b : Fin 6, Good c.val (b.val+3) →
    ∀ n : Fin 9, ∃ t : Fin 3, ∃ s : Fin 9,
      OK s.val ∧ s.val+c.val*t.val^(b.val+3) ≡ n.val [MOD 9] := by decide

private lemma fail_menu :
    ∀ c : Fin 9, ∀ b : Fin 6, ¬ Good c.val (b.val+3) →
    ∃ n : Fin 9, ∀ t s : Fin 9,
      OK s.val → ¬ s.val+c.val*t.val^(b.val+3) ≡ n.val [MOD 9] := by decide

theorem tiny_tail {c d : ℕ} (hd : 3≤d) (h : Good c d) (n : ℕ) :
    ∃ t : Fin 3, ∀ q : ℕ, 0<q → ∃ x y z : ℕ,
      x^3+y^3+z^3+c*t.val^d ≡ n [MOD q] := by
  obtain ⟨t,s,hs,e⟩ := menu ⟨c%9,mod_lt _ (by decide)⟩
    ⟨(d-3)%6,mod_lt _ (by decide)⟩ ((good_reduce hd).mpr h) ⟨n%9,mod_lt _ (by decide)⟩
  have ee : s.val+c*t.val^d ≡ n [MOD 9] := by
    exact ((((mod_modEq c 9).symm.mul (reduce t.val hd)).add_left s.val).trans e).trans
      (mod_modEq n 9)
  refine ⟨t,?_⟩
  intro q hq
  obtain ⟨m,hm⟩ := mod_compl (Nat.mul_pos (by decide : 0<9) hq) (c*t.val^d) n
  rw [add_comm] at hm
  have es : m ≡ s.val [MOD 9] :=
    ModEq.add_right_cancel' (c*t.val^d) ((hm.of_dvd (dvd_mul_right _ _)).trans ee.symm)
  have hOK : OK m := by
    unfold OK
    rw [show m%9=s.val%9 from es]
    exact hs
  obtain ⟨x,y,z,e'⟩ := triple hOK q hq
  exact ⟨x,y,z,(e'.add_right _).trans (hm.of_dvd (dvd_mul_left _ _))⟩

theorem criterion {c d : ℕ} (hd : 3≤d) :
    (∀ n q : ℕ, 0<q → Mixed c d n q) ↔ Good c d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨n,hn'⟩ := fail_menu ⟨_,mod_lt c (by decide)⟩ ⟨_,mod_lt (d-3) (by decide)⟩
      (fun e => hn ((good_reduce hd).mp e))
    obtain ⟨x,y,z,t,e⟩ := h n.val 9 (by decide)
    let m := x^3+y^3+z^3
    have hs : OK (m%9) := by
      unfold OK
      rw [Nat.mod_mod]
      exact three_mod x y z
    apply hn' ⟨_,mod_lt t (by decide)⟩ ⟨_,mod_lt m (by decide)⟩ hs
    have ht := ((mod_modEq t 9).pow ((d-3)%6+3)).trans (reduce t hd).symm
    exact ((mod_modEq m 9).add ((mod_modEq c 9).mul ht)).trans e
  · intro h n q hq
    obtain ⟨t,ht⟩ := tiny_tail hd h n
    obtain ⟨x,y,z,e⟩ := ht q hq
    exact ⟨x,y,z,t.val,e⟩

theorem valid_carrier {c d : ℕ} (hc : Full 3 c) (hd : 3≤d) (x y z t : ℕ) :
    SumOfRPowerful 3 (x^3+y^3+z^3+c*t^d) := by
  refine ⟨[x^3,y^3,z^3,c*t^d],by simp,?_,by simp [add_assoc]⟩
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact full_pow x 3
  · exact full_pow y 3
  · exact full_pow z 3
  · exact full_mul hc (full_of_le_full _ _ hd (full_pow _ _))

theorem usable_coefficient (d : ℕ) :
    let c : ℕ := if 6∣d then 16 else 1
    Good c d ∧ Full 3 c := by
  dsimp only
  split
  · exact ⟨⟨by decide,Or.inr ⟨by decide,by decide⟩⟩,
      full_of_le_full _ _ (show 3≤4 by decide) (full_pow 2 4)⟩
  · rename_i h
    exact ⟨⟨by decide,Or.inl h⟩,Full.one_right 3⟩

#print axioms tiny_tail
#print axioms criterion
#print axioms valid_carrier
#print axioms usable_coefficient
end Erdos1107.Three
