import FlatTail
import FlatShape
/-! 饱和权：固定模数上的奇素数只作二选一。 -/
namespace Erdos1107.Flex.Flat
open Nat

def Safe (d m H : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ d → p ∣ m → p ∣ H ∨ p^3 ∣ m

def weight (S d m : ℕ) := (out S (2*m))^4*d^3

lemma weight_full (S d m : ℕ) : Full 3 (weight S d m) :=
  full_mul (full_of_le_full 3 _ (by decide : 3≤4) (full_pow _ _)) (full_pow _ _)

lemma weight_mod (S d m : ℕ) : weight S d m ≡ d^3 [MOD 8] := by
  have hn : ¬2 ∣ out S (2*m) := Nat.prime_two.coprime_iff_not_dvd.mp
    ((out_coprime _ _).symm.of_dvd_left (dvd_mul_right _ _))
  simpa [weight,←pow_mul] using ((sq8 hn).pow 2).mul_right (d^3)

lemma fixed_clear {H m F S d : ℕ} (hs : 0<S) (h8 : 8 ∣ S) (hf : 2 ∣ F)
    (hg : Nat.gcd F S ∣ 8) (hd : Safe d m H)
    (ha : ¬2 ∣ H → 2 ∣ m → m ≡ d^3*(F*H) [MOD 8]) :
    Clear H m (weight S d m*(F*H)) (weight S d m*S) := by
  let W := weight S d m
  intro p hp hM he
  by_cases hH : p ∣ H
  · exact .inl hH
  right
  by_cases h2 : p=2
  · subst p
    have hm : 2 ∣ m := (he.dvd_iff (dvd_refl _)).mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hf _) _)
    exact ⟨dvd_mul_of_dvd_right h8 _,
      (ha hH hm).trans ((weight_mod S d m).symm.mul_right _)⟩
  have hn : ¬p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnot (h : p ∣ S) : ¬p ∣ F := by
    intro hv
    exact hn (hp.dvd_of_dvd_pow (show p ∣ 2^3 from dvd_trans (Nat.dvd_gcd hv h) hg))
  have hw (h : p ∣ W) : p ∣ m := (he.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left h _)
  have hpW : p ∣ W := by
    rcases hp.dvd_mul.mp hM with h|h
    · exact h
    by_cases hm : p ∣ m
    · have hb := (he.dvd_iff (dvd_refl _)).mp hm
      exact (hp.dvd_mul.mp hb).resolve_right (fun hv =>
        ((hp.dvd_mul.mp hv).resolve_left (hnot h) : p ∣ H) |> hH)
    have hu : ¬p ∣ 2*m := fun hh => hm ((hp.dvd_mul.mp hh).resolve_left hn)
    exact dvd_mul_of_dvd_left (dvd_pow (in_out hp hs h hu) (by decide : 4≠0)) _
  have hm : p ∣ m := hw hpW
  have hpD : p ∣ d := by
    rcases hp.dvd_mul.mp hpW with h|h
    · have hu := hp.dvd_of_dvd_pow h
      exact False.elim ((hp.coprime_iff_not_dvd.mp
        ((out_coprime S (2*m)).symm.of_dvd_left (dvd_mul_of_dvd_right hm _))) hu)
    exact hp.dvd_of_dvd_pow h
  have hl : p^3 ∣ W := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpD _) _
  exact ⟨dvd_mul_of_dvd_left hl _,
    (modEq_zero_iff_dvd.mpr ((hd p hp hpD hm).resolve_left hH)).trans
      (modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hl _)).symm⟩

def Clause (q m H : ℕ) : Prop :=
  ¬2 ∣ H → m ≡ 6*H [MOD 8] → q%4=3 ∧ Safe q m H

def Table (L F S : ℕ) : Prop :=
  Strip L F S ∧ 0<S ∧ S≤10^25 ∧ L≤10^21 ∧ 8 ∣ S ∧ 2 ∣ F ∧ Nat.gcd F S ∣ 8

theorem select {q m H : ℕ} (hq : 0<q) (hc : Clause q m H) :
    ∃ L F S d, Table L F S ∧ 0<d ∧ d≤2*q ∧ Safe d m H ∧
      (¬2 ∣ H → 2 ∣ m → m ≡ d^3*(F*H) [MOD 8]) := by
  have ht : Table 210345591743828864978 1390087679875874650678802 3964245792455552435037360 :=
    ⟨two,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hu : Table 143143036 821362084 1996703280 :=
    ⟨four,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hs : Safe 1 m H := fun _ hp hd => False.elim (hp.not_dvd_one hd)
  by_cases hz : 2 ∣ H ∨ ¬ 2 ∣ m ∨ 8 ∣ m
  · refine ⟨_,_,_,2,hu,by decide,by omega,?_,?_⟩
    · intro p hp hd hm
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact hz.elim Or.inl (fun h => Or.inr (h.resolve_left (not_not.mpr hm)))
    · intro hh hm
      unfold Nat.ModEq
      omega
  by_cases h4 : m%8=4
  · refine ⟨_,_,_,1,hu,by decide,by omega,hs,?_⟩
    intro hh _
    unfold Nat.ModEq
    omega
  by_cases h2 : m ≡ 2*H [MOD 8]
  · refine ⟨_,_,_,1,ht,by decide,by omega,hs,?_⟩
    intro _ _
    unfold Nat.ModEq at *
    omega
  have h6 : m ≡ 6*H [MOD 8] := by unfold Nat.ModEq at *;omega
  obtain ⟨h3,hq'⟩ := hc (by omega) h6
  refine ⟨_,_,_,q,ht,hq,by omega,hq',?_⟩
  intro hh _
  have ho : ¬2 ∣ q := by omega
  have e : q^3 ≡ q [MOD 8] := by simpa [←pow_succ] using (sq8 ho).mul_right q
  apply ModEq.trans _ (e.symm.mul_right _)
  rw [←mul_assoc]
  apply h6.trans
  apply ModEq.mul_right
  unfold Nat.ModEq
  omega

#print axioms weight_full
#print axioms weight_mod
#print axioms fixed_clear
#print axioms select
end Erdos1107.Flex.Flat
