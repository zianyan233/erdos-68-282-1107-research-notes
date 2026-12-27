import WedgeBox
import BinOriginal
namespace E68.Wedge
open Finset E68.Bins
noncomputable section
set_option maxHeartbeats 1000000

variable {T L D c W : ℕ}

def qrow (D c : ℕ) (a : Fin (T+1) → ℤ) (j : Fin (T+1)) :=
  a j * (D:ℤ)^(c-j.val)

def denom (D c : ℕ) (i : Fin (L+1)) := D^(i.val-c)

def table (D c : ℕ) (b : ℕ → ℕ) (i : Fin (L+1)) (j : Fin (T+1)) :=
  if j.val ≤ i.val then b (i.val-j.val) * D^((i.val-c)+(c-j.val)-(i.val-j.val))
  else 0

theorem weights (hD : 0<D) (a : Fin (T+1) → ℤ) (b : ℕ → ℕ) (i : Fin (L+1)) :
    (denom D c i:ℝ) * conv (qrow D c a) (bins D b) L i.val =
    (↑(∑ j, a j * table D c b i j):ℝ) := by
  have hp : 0 < (D:ℝ) := by positivity
  simp only [conv,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left (And.intro h (by omega)),table,ite_eq_left h,qrow,bins,denom]
    push_cast
    have he : (D:ℝ)^(i.val-c)*D^(c-j.val) =
        D^((i.val-c)+(c-j.val)-(i.val-j.val)) * (D:ℝ)^(i.val-j.val) := by
      rw [←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
    field_simp
    linarith only [congrArg (fun u : ℝ => (a j:ℝ)*b (i.val-j.val)*u) he]
  · simp [h,table]

def OK (D c W : ℕ) (w : Fin (L+1) → Bool) (U : Fin (T+1) → ℕ)
    (b : ℕ → ℕ) := Good U (table D c b) (denom D c) W w

def Fits (D c W : ℕ) (w : Fin (L+1) → Bool) (U : Fin (T+1) → ℕ)
    (f : ℕ → ℝ) (a : Fin (T+1) → ℤ) (p : Fin (L+1) → ℤ) (h : ℕ) :=
  First (qrow D c a) h ∧ (∀ j, |a j| ≤ U j) ∧
  ∀ i : Fin (L+1), (w i = false → p i=0) ∧
    W * |conv (qrow D c a) f L i.val - p i| < (1:ℝ) ∧
    (denom D c i ≤ W → conv (qrow D c a) f L i.val = (p i:ℝ))

theorem build {U : Fin (T+1) → ℕ} {w : Fin (L+1) → Bool} {b : ℕ → ℕ}
    (hD : 0<D) (hw : 0<W) (hb : OK D c W w U b) :
    ∃ a p h, Fits D c W w U (bins D b) a p h := by
  have hn (i : Fin (L+1)) : 0 < denom D c i := by unfold denom;positivity
  obtain ⟨a,p,⟨j,hj⟩,ha,hp⟩ := pigeon hn hw (show Good U (table D c b) (denom D c) W w from hb)
  obtain ⟨h,hf⟩ := first (q:=qrow D c a) ⟨j,mul_ne_zero hj (pow_ne_zero _ (by positivity))⟩
  refine ⟨a,p,h,hf,ha,fun i => ⟨(hp i).1,?_,?_⟩⟩
  · have hi : (0:ℝ) < denom D c i := by exact_mod_cast hn i
    apply lt_of_mul_lt_mul_left _ hi.le
    rw [mul_one,mul_left_comm,←abs_of_pos hi,←abs_mul]
    rw [abs_of_pos hi,mul_sub,weights hD]
    exact_mod_cast (hp i).2.1
  · intro he
    have hi : (0:ℝ) < denom D c i := by exact_mod_cast hn i
    apply mul_left_cancel₀ hi.ne'
    rw [weights hD]
    exact_mod_cast (hp i).2.2 he

#print axioms weights
#print axioms build
end
end E68.Wedge
