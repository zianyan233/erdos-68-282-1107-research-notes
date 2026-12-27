import QuarticOdd
/-! 两个四元型统一覆盖全部素数幂，选择只依赖目标模 16。 -/
namespace Erdos1107.Quartic
open Nat
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def sel (n : ℕ) : ℕ := if 0<n%16 ∧ n%16≤10 then 5 else 11
lemma sel_range (n : ℕ) : sel n = 5 ∨ sel n = 11 := by unfold sel;split <;> simp

private def ticket : Fin 32 → ℕ × ℕ × ℕ × ℕ
  | 0 => (3,1,1,1)
  | 1 => (1,0,0,0)
  | 2 => (1,1,0,0)
  | 3 => (2,0,1,0)
  | 4 => (3,0,1,0)
  | 5 => (3,1,1,0)
  | 6 => (3,0,0,1)
  | 7 => (3,1,0,1)
  | 8 => (0,0,1,1)
  | 9 => (1,0,1,1)
  | 10 => (1,1,1,1)
  | 11 => (2,0,0,1)
  | 12 => (3,0,0,1)
  | 13 => (3,1,0,1)
  | 14 => (0,0,1,1)
  | 15 => (1,0,1,1)
  | 16 => (1,1,1,1)
  | 17 => (3,0,0,0)
  | 18 => (3,1,0,0)
  | 19 => (0,0,1,0)
  | 20 => (1,0,1,0)
  | 21 => (1,1,1,0)
  | 22 => (1,0,0,1)
  | 23 => (1,1,0,1)
  | 24 => (2,0,1,1)
  | 25 => (3,0,1,1)
  | 26 => (3,1,1,1)
  | 27 => (0,0,0,1)
  | 28 => (1,0,0,1)
  | 29 => (1,1,0,1)
  | 30 => (2,0,1,1)
  | 31 => (3,0,1,1)
  | _ => (0,0,0,0)

private lemma dyadic (n a : ℕ) : Hit (sel n) n (2^a) := by
  have h : ∀ u : Fin 32, let t := ticket u;
      (t.1%2=1 ∨ t.2.1%2=1 ∨ t.2.2.1%2=1 ∨ t.2.2.2%2=1) ∧
      Q (sel u.val) t.1 t.2.1 t.2.2.1 t.2.2.2 ≡ u.val [MOD 32] := by decide
  let u : Fin 32 := ⟨n%32,mod_lt _ (by decide)⟩
  let t := ticket u
  have es : sel u.val = sel n := by
    unfold sel
    dsimp only [u]
    rw [Nat.mod_mod_of_dvd _ (by decide : 16∣32)]
  have e : Q (sel n) t.1 t.2.1 t.2.2.1 t.2.2.2 ≡ n [MOD 32] := by
    rw [←es]
    exact (h u).2.trans (mod_modEq n 32)
  refine strong_lift (h:=4) prime_two (by decide) ⟨1,rfl,by decide⟩ ?_ e a
  have f {x : ℕ} (hx : x%2=1) : x.Coprime 2 :=
    (prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  rcases (h u).1 with hx|hy|hz|hw
  · exact Or.inl (f hx)
  · exact Or.inr (Or.inl (f hy))
  · exact Or.inr (Or.inr (Or.inl ((by decide : (3^5:ℕ).Coprime 2).mul_left (f hz))))
  · have hc : (sel n^5).Coprime 2 := by
      rcases sel_range n with h'|h' <;> rw [h'] <;> decide
    exact Or.inr (Or.inr (Or.inr (hc.mul_left (f hw))))

theorem two_menu (n q : ℕ) (hq : 0<q) : Hit (sel n) n q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases h : p=2
    · subst p; exact dyadic n k
    exact odd hp h (sel_range n) n k
  | coprime q t hq ht h ih ih' => exact glue h (ih (by omega)) (ih' (by omega))

theorem prescribed_tail {v : ℕ} (hv : Full 4 v) (n : ℕ) :
    ∃ b : ℕ, (b=5 ∨ b=11) ∧ ∀ q : ℕ, 0<q → ∃ x y z w : ℕ,
     Q b x y z w + v ≡ n [MOD q] ∧ SumOfRPowerful 4 (Q b x y z w + v) := by
  obtain ⟨s,hs⟩ := mod_compl (by decide : 0<16) v n
  refine ⟨sel s,sel_range _,?_⟩
  intro q hq
  obtain ⟨t,ht⟩ := mod_compl (Nat.mul_pos (by decide : 0<16) hq) v n
  have es : t ≡ s [MOD 16] :=
    ModEq.add_left_cancel' v ((ht.of_dvd (dvd_mul_right _ _)).trans hs.symm)
  have e : sel t = sel s := by unfold sel; rw [show t%16=s%16 from es]
  have hh := two_menu t q hq
  rw [e] at hh
  obtain ⟨x,y,z,w,h⟩ := hh
  refine ⟨x,y,z,w,(h.add_right _).trans ?_,?_⟩
  · rw [add_comm]; exact ht.of_dvd (dvd_mul_left _ _)
  refine ⟨[x^4,y^4,3^5*z^4,(sel s)^5*w^4,v],by simp,?_,by simp [Q,add_assoc]⟩
  intro u h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact full_pow _ _
  · exact full_pow _ _
  · exact full_mul (full_of_le_full 4 _ (by decide : 4≤5) (full_pow 3 5)) (full_pow z 4)
  · exact full_mul (full_of_le_full 4 _ (by decide : 4≤5) (full_pow _ 5)) (full_pow w 4)
  · exact hv
#print axioms two_menu
#print axioms prescribed_tail
end Erdos1107.Quartic
