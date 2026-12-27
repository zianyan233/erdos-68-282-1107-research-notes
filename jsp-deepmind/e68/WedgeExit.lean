import WedgeWeight

namespace E68.Wedge
open Finset E68.Hyper E68.Bins E68.Differences
noncomputable section
set_option maxHeartbeats 1300000

variable {m x T L D c J : ℕ}

def trueBin (m x t : ℕ) := ∑ p ∈ group m x t, (E68.Hyper.atom p:ℝ)

theorem original_box {U : Fin (T+1) → ℕ} {w : Fin (L+1) → Bool}
    (hD : 0<D) (hw : 0<J) (hp : Paid m x D L)
    (hb : OK D c J w U (loads m x D)) :
    ∃ a p h, Fits D c J w U (trueBin m x) a p h := by
  obtain ⟨a,p,h,hf,hu,ha⟩ := build hD hw hb
  refine ⟨a,p,h,hf,hu,fun i => ?_⟩
  have he : conv (qrow D c a) (trueBin m x) L i.val =
      conv (qrow D c a) (bins D (loads m x D)) L i.val := by
    unfold conv
    apply sum_congr rfl
    intro j _
    rw [load hD hp _ (by omega : i.val-j.val ≤ L)]
    rfl
  rw [he];exact ha i

def pad (p : Fin (L+1) → ℤ) (t : ℕ) := if h : t<L+1 then p ⟨t,h⟩ else 0

def pSum (T : ℕ) (p : Fin (L+1) → ℤ) (h : ℕ) :=
  ∑ t ∈ range (T+L+1), (t.choose h:ℤ) * pad p t

def remn (q : Fin (T+1) → ℤ) (p : Fin (L+1) → ℤ) (h : ℕ) (f : ℕ → ℝ) (R : ℝ) :=
  (∑ t ∈ range (T+L+1), (t.choose h:ℝ)*(conv q f L t - pad p t)) +
  (moment q h:ℝ)*(R - ∑ t ∈ range (L+1), f t)

theorem read {q : Fin (T+1) → ℤ} {h : ℕ} (hf : First q h)
    (p : Fin (L+1) → ℤ) (f : ℕ → ℝ) (R : ℝ) :
    (moment q h:ℝ)*R = (pSum T p h:ℝ)+remn q p h f R := by
  simp only [remn,pSum,mul_sub,sum_sub_distrib,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  linarith only [weighted (L:=L) hf f]

theorem original {U : Fin (T+1) → ℕ} {w : Fin (L+1) → Bool}
    (hm : 1≤m) (hD : 0<D) (hw : 0<J) (hp : Paid m x D L)
    (hb : OK D c J w U (loads m x D)) :
    ∃ a p h, Fits D c J w U (trueBin m x) a p h ∧
      (↑(W m):ℤ)*moment (qrow D c a) h ≠ 0 ∧
      ∃ v : ℤ, (↑((↑(W m):ℤ)*moment (qrow D c a) h):ℝ)*
        (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) - v =
        (W m:ℝ)*remn (qrow D c a) p h (trueBin m x) (resid m 0) := by
  obtain ⟨a,p,h,hf⟩ := original_box hD hw hp hb
  obtain ⟨u,hu⟩ := clear_initial hm 1
  rw [one_mul] at hu
  have hz : (↑(W m):ℤ) ≠ 0 := by exact_mod_cast (Wpos m).ne'
  refine ⟨a,p,h,hf,mul_ne_zero hz hf.1.2.1,u*moment (qrow D c a) h+(W m:ℤ)*pSum T p h,?_⟩
  have he := read hf.1 p (trueBin m x) (resid m 0)
  unfold S at hu
  push_cast
  linarith only [congrArg (fun x : ℝ => (moment (qrow D c a) h:ℝ)*x) hu,
    congrArg (fun x : ℝ => (W m:ℝ)*x) he]

#print axioms original_box
#print axioms read
#print axioms original
end
end E68.Wedge
