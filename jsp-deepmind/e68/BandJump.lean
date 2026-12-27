import BandLift
import SparseMod

namespace E68.Bands
open Finset
noncomputable section
set_option maxHeartbeats 1050000

def packs (n : ℕ) (s : ℕ → Prop) [DecidablePred s] : ℕ :=
  ∑ ik ∈ (Icc 2 n ×ˢ Icc 2 n).filter (fun p => s (p.1*p.2)),
    n.factorial / (ik.1.factorial^ik.2)

def V (n : ℕ) : ℕ := packs n (· ≤ n)
def high (n : ℕ) : ℕ := packs n (· = n)
def X (s : ℝ) (n : ℕ) : ℝ := (n.factorial:ℝ)*s - U n - V n

def Represent (s : ℝ) (n r H : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ H ∧ ∃ w : ℤ, |w| ≤ H ∧ ∃ c : ℕ → ℤ,
    (a:ℝ)*X s n = (↑(w + ∑ j ∈ range (r+1), c j * high (n+j):ℤ):ℝ)

def Residue (s : ℝ) (n P H : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ H ∧ ∃ v : ℤ, |v| ≤ H ∧ ∃ z : ℤ,
    (a:ℝ)*n.factorial*s = (a:ℝ)*U n - v + (P:ℝ)*z

theorem packs_dvd {n P m : ℕ} (hp : P ∣ n.factorial) (hm : n ≤ m)
    (hc : Nat.Coprime P ((m/2).factorial)) {s : ℕ → Prop}
    [DecidablePred s] (hs : ∀ l, s l → l ≤ n) : P ∣ packs n s := by
  unfold packs
  apply Finset.dvd_sum
  rintro ⟨i,k⟩ hik
  simp only [mem_filter,mem_product,mem_Icc] at hik
  have hi := hs _ hik.2
  have h2 := Nat.mul_le_mul_left i hik.1.2.1
  have h3 : i ≤ m/2 := by omega
  have hd := (Sparse.packs i k).trans (Nat.factorial_dvd_factorial hi)
  have hu := (Nat.Coprime.of_dvd_right (Nat.factorial_dvd_factorial h3) hc).pow_right k
  apply hu.dvd_mul_left.mp
  rw [Nat.mul_div_cancel' hd]
  exact hp

theorem represented {s : ℝ} {n r H P m : ℕ} (hr : Represent s n r H)
    (hp : P ∣ n.factorial) (hm : n+r ≤ m)
    (hc : Nat.Coprime P ((m/2).factorial)) : Residue s n P H := by
  obtain ⟨a,ha,ha',w,hw,c,he⟩ := hr
  have h1 : P ∣ V n := packs_dvd hp (by omega) hc (fun _ h => h)
  have h2 : (P:ℤ) ∣ ∑ j ∈ range (r+1), c j * high (n+j) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hh : P ∣ high (n+j) :=
      packs_dvd (hp.trans (Nat.factorial_dvd_factorial (by omega))) (by omega)
        hc (fun _ h => le_of_eq h)
    apply dvd_mul_of_dvd_right
    exact_mod_cast hh
  obtain ⟨u,hu⟩ := h1
  obtain ⟨t,ht⟩ := h2
  refine ⟨a,ha,ha',-w,by rwa [abs_neg],(a:ℤ)*u+t,?_⟩
  rw [ht,X,hu] at he
  push_cast at he ⊢
  linarith only [he]

/-- 两格点判据对任意同一个实数成立，甚至不需要先知道它是有理数。 -/
theorem twoResidues {s : ℝ} {n d t H P : ℕ} (hn : 1 ≤ n)
    (hs : 4*H ≤ scale (n+d) d)
    (hl : guardSize n d * (3*H) < scale n t)
    (hp : 3*scale n t*H^2 < P) :
    ¬ (Residue s n P H ∧ Residue s (n+t) P H) := by
  rintro ⟨⟨a,ha,ha',v,hv,z,hz⟩,⟨b,hb,hb',w,hw,u,hu⟩⟩
  apply cannot_move hn ha hb hb' hw ((Nat.mul_le_mul_left 4 ha').trans hs) hl
    (v := v)
  apply liftsCross hn ha' hb' hv hw hp
  refine ⟨(a:ℤ)*u-(b:ℤ)*scale n t*z,?_⟩
  have hfac : (n+t).factorial = n.factorial*scale n t :=
    (Nat.factorial_mul_ascFactorial n t).symm
  rw [hfac,Nat.cast_mul] at hu
  have he : (b:ℝ)*scale n t*((a:ℝ)*U n-v) - (a:ℝ)*((b:ℝ)*U (n+t)-w) =
      (P:ℝ)*(a*u-b*(scale n t:ℝ)*z) := by
    linarith only [congrArg (fun x : ℝ => (b:ℝ)*scale n t*x) hz,
      congrArg (fun x : ℝ => (a:ℝ)*x) hu]
  exact_mod_cast he

theorem twoJumps {s : ℝ} {n d t H P r : ℕ} (hn : 1 ≤ n)
    (hs : 4*H ≤ scale (n+d) d)
    (hl : guardSize n d * (3*H) < scale n t)
    (hp : 3*scale n t*H^2 < P)
    (hd : P ∣ n.factorial)
    (hc : Nat.Coprime P (((n+t+r)/2).factorial)) :
    ¬ (Represent s n r H ∧ Represent s (n+t) r H) := by
  rintro ⟨h1,h2⟩
  exact twoResidues hn hs hl hp ⟨represented h1 hd (by omega) hc,
    represented h2 (hd.trans (Nat.factorial_dvd_factorial (by omega))) le_rfl hc⟩

end
#print axioms represented
#print axioms twoResidues
#print axioms twoJumps
end E68.Bands
