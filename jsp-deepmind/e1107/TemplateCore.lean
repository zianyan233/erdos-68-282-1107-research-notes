import Raise
import Mathlib.Algebra.BigOperators.Fin
import PrimeSkeleton
import Mathlib.Data.Nat.Factorization.Induction

namespace Erdos1107.Template
open Nat Finset

def body (r b : ℕ) (x : Fin (r-1) → ℕ) (z : ℕ) :=
  (∑ i, x i^r) + b^(r+1)*z^r

def Blueprint (r b n : ℕ) : Prop :=
  b.Prime ∧ ¬r ∣ b-1 ∧ ∃ x z, 1+body r b x z ≡ n [MOD r^3]

lemma select_ones {r : ℕ} (hr : 0<r) (s j : ℕ) (hj : j≤s) :
    ∃ f : Fin s → ℕ, (∑ i, f i^r) = j := by
  induction s generalizing j with
  | zero =>
    have he : j=0 := by omega
    exact ⟨fun _ => 0,by simp [he]⟩
  | succ s ih =>
    cases j with
    | zero => exact ⟨fun _ => 0,by simp [zero_pow hr.ne']⟩
    | succ j =>
      obtain ⟨f,hf⟩ := ih j (by omega)
      refine ⟨Fin.cons 1 f,?_⟩
      rw [Fin.sum_univ_succ]
      simp [hf,add_comm]

lemma avoid_r {r b : ℕ} (hr : 3≤r) (hb : 0<b) (he : r ∣ b+1) :
    b.Coprime r ∧ ¬ r ∣ b-1 := by
  constructor
  · refine coprime_of_dvd fun p pp hp hp' => ?_
    exact pp.not_dvd_one ((Nat.dvd_add_iff_right hp).mpr (dvd_trans hp' he))
  · intro h
    have h1 : r ∣ 2 := (Nat.dvd_add_iff_right h).mpr (by rwa [show b-1+2=b+1 by omega])
    have := Nat.le_of_dvd (by decide : 0<2) h1
    omega

def Hits (r b n q : ℕ) : Prop :=
  ∃ y x z, y^r+body r b x z ≡ n [MOD q]

lemma congr_body (r b : ℕ) {x x' : Fin (r-1) → ℕ} {z z' q : ℕ}
    (hx : ∀ i, x i ≡ x' i [MOD q]) (hz : z ≡ z' [MOD q]) :
    body r b x z ≡ body r b x' z' [MOD q] := by
  unfold body
  apply ModEq.add _ ((hz.pow _).mul_left _)
  generalize (univ : Finset (Fin (r-1)))=s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact ((hx j).pow r).add ih

lemma hits_coprime {r b n q t : ℕ} (h : q.Coprime t) (hq : Hits r b n q) (ht : Hits r b n t) :
    Hits r b n (q*t) := by
  obtain ⟨y,x,z,e⟩ := hq
  obtain ⟨y',x',z',e'⟩ := ht
  obtain ⟨a,ha,ha'⟩ := chineseRemainder h y y'
  obtain ⟨d,hd,hd'⟩ := chineseRemainder h z z'
  let c (i : Fin (r-1)) := chineseRemainder h (x i) (x' i)
  refine ⟨a,fun i => (c i).val,d,(modEq_and_modEq_iff_modEq_mul h).mp ⟨?_,?_⟩⟩
  · apply ModEq.trans _ e
    exact (ha.pow _).add (congr_body r b (fun i => (c i).property.1) hd)
  · apply ModEq.trans _ e'
    exact (ha'.pow _).add (congr_body r b (fun i => (c i).property.2) hd')

theorem realizes {r : ℕ} (hr : 3≤r) (b y z : ℕ) (x : Fin (r-1) → ℕ) :
    SumOfRPowerful r (y^r+body r b x z) := by
  refine ⟨y^r :: b^(r+1)*z^r :: List.ofFn (fun i => x i^r),?_,?_,?_⟩
  · simp only [List.length_cons,List.length_ofFn]; omega
  · intro a h
    simp only [List.mem_cons,List.mem_ofFn] at h
    rcases h with rfl|rfl|⟨i,rfl⟩
    · exact full_pow _ _
    · exact full_mul (full_of_le_full r _ (Nat.le_succ _) (full_pow b _)) (full_pow z _)
    · exact full_pow _ _
  · simp only [List.sum_cons,List.sum_ofFn,body,add_comm (b^(r+1)*z^r)]


def Good (r b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → ¬ r ∣ p-1

lemma hits_good {r b p : ℕ} (hr : 3≤r) (hb : Good r b)
    (hp : p.Prime) (hd : ¬p ∣ r) (n k : ℕ) : Hits r b n (p^k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,z,he⟩ := general_skeleton (p:=p) (by omega : 0<r) (hb p hp) n
  have he' : 1+body r b x z ≡ n [MOD 1^2*p] := by
    simpa only [body,add_assoc,one_pow,one_mul] using he
  have hs : r.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  obtain ⟨y,_,hy⟩ := lift_one (r:=r) hp (by decide : 0<1) hp.pos (dvd_refl p)
    ⟨r,(one_mul _).symm,hs⟩ he' k
  exact ⟨y,x,z,hy⟩

lemma hits_from_powers {r b n : ℕ}
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, Hits r b n (p^k)) (q : ℕ) (hq : 0<q) :
    Hits r b n q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact h p hp k
  | coprime q t hq ht h ih ih' => exact hits_coprime h (ih (by omega)) (ih' (by omega))

lemma hits_from_cubic {r b n : ℕ} (hr : 3≤r) (hb : Good r b)
    (hs : ∃ x z, 1+body r b x z ≡ n [MOD r^3]) (q : ℕ) (hq : 0<q) :
    Hits r b n q := by
  apply hits_from_powers _ q hq
  intro p hp k
  have h0 : 0<r := by omega
  by_cases hd : p ∣ r
  · obtain ⟨x,z,he⟩ := hs
    rw [show r^3=r^2*r by ring] at he
    obtain ⟨y,_,hy⟩ := lift_one (r:=r) hp h0 h0 hd
      ⟨1,(mul_one r).symm,coprime_one_left _⟩ he k
    exact ⟨y,x,z,hy⟩
  · exact hits_good hr hb hp hd n k

def LargeHits (r b n : ℕ) : Prop :=
  ∀ (q L : ℕ), 0<q →
      ∃ (y z : ℕ) (x : Fin (r-1) → ℕ),
        L<y ∧ L<z ∧ (∀ j, L<x j) ∧
        y^r + body r b x z ≡ n [MOD q] ∧
        SumOfRPowerful r (y^r + body r b x z)

theorem enlarge {r b n : ℕ} (hr : 3≤r) (h : ∀ q, 0<q → Hits r b n q) :
    LargeHits r b n := by
  intro q L hq
  obtain ⟨y,x,z,e⟩ := h q hq
  let f (u : ℕ) := u+q*(L+1)
  have fl (u : ℕ) : L<f u := by
    have := Nat.le_mul_of_pos_left (L+1) hq
    dsimp [f]; omega
  have fe (u : ℕ) : f u ≡ u [MOD q] := by
    have h0 : q*(L+1) ≡ 0 [MOD q] := modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)
    simpa only [f,add_zero] using h0.add_left u
  exact ⟨f y,f z,fun j => f (x j),fl _,fl _,fun j => fl _,
    (((fe y).pow r).add (congr_body _ _ (fun j => fe (x j)) (fe z))).trans e,
    realizes hr _ _ _ _⟩

#print axioms realizes
#print axioms hits_from_cubic
#print axioms enlarge
end Erdos1107.Template
