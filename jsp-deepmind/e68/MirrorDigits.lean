import MirrorGap
import MirrorSign

namespace E68.Mirror
open E68.Differences E68.Transfer E68.Hyper
noncomputable section
set_option maxHeartbeats 1200000

theorem notbad {h : ℝ} {n : ℕ} :
    ¬bad h n ↔ ∃ u : ℤ, |n.factorial*h-(u:ℝ)| ≤ r 1 n := by
  let x : ℝ := n.factorial*h
  constructor
  · intro hg
    by_cases ht : r 1 n < Int.fract x
    · have hi : 1-r 1 n ≤ Int.fract x :=
        not_lt.mp (fun hx => hg ⟨ht,hx⟩)
      refine ⟨⌊x⌋+1,?_⟩
      change |x-((↑(⌊x⌋+1:ℤ)):ℝ)| ≤ _
      rw [Int.cast_add,Int.cast_one,←sub_sub,←Int.fract,abs_le]
      constructor <;> linarith [Int.fract_lt_one x,ρpos n]
    · refine ⟨⌊x⌋,?_⟩
      change |Int.fract x| ≤ _
      rw [abs_of_nonneg (Int.fract_nonneg x)]
      exact le_of_not_gt ht
  · rintro ⟨u,hu⟩ ⟨hx,hy⟩
    change |x-(u:ℝ)| ≤ _ at hu
    change r 1 n < Int.fract x at hx
    change Int.fract x < 1-r 1 n at hy
    rw [abs_le] at hu
    rw [Int.fract] at hx hy
    have h1 : (0:ℝ) < (u:ℝ)-⌊x⌋ := by linarith
    have h2 : (u:ℝ)-⌊x⌋ < (1:ℝ) := by linarith
    have : (0:ℤ) < u-⌊x⌋ := by exact_mod_cast h1
    have : u-⌊x⌋ < (1:ℤ) := by exact_mod_cast h2
    omega

def Digits (h : ℝ) (z : ℤ) (e : ℕ → ℤ) :=
  Tiny e ∧ HasSum (fun t : ℕ => (e (t+3):ℝ)/(t+3).factorial) (h-(z:ℝ)/2)

theorem make_digits {h : ℝ} (hm : F (X+h)+F (X-h) = 2*S) :
    ∃ z e, Digits h z e := by
  have hw (n : ℕ) : ∃ u : ℤ, 2 ≤ n → |n.factorial*h-(u:ℝ)| ≤ r 1 n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨u,hu⟩ := notbad.mp ((mirror_iff h).mp hm n hn)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,by intro ha; contradiction⟩
  choose u hu using hw
  let b (n : ℕ) := n.factorial*h - (u n:ℝ)
  let e (n : ℕ) := u n - (n:ℤ) * u (n-1)
  have hr (n : ℕ) (_hn : 2 ≤ n) :
      b (n+1)+e (n+1)=((n:ℝ)+1)*b n := by
    simp only [b,e,Nat.add_sub_cancel,Nat.factorial_succ]
    push_cast; ring
  have he : Tiny e := by
    rintro (_|n) hn
    · omega
    have hi := hr n (by omega)
    have hc : |(e (n+1):ℝ)| < 2 := by
      have hh : (e (n+1):ℝ) = ((n:ℝ)+1)*b n - b (n+1) := by linarith
      rw [hh]
      apply lt_of_le_of_lt (abs_sub _ _)
      rw [abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      have h1 : |b n| ≤ r 1 n := hu n (by omega)
      have h2 : |b (n+1)| ≤ r 1 (n+1) := hu _ (by omega)
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n:ℝ)+1),
        r_step n,ρhalf (by omega : 2 ≤ n+1)]
    have : |e (n+1)| < 2 := by exact_mod_cast hc
    omega
  have hb : b 2 = σ e 2 := σunique he b hu hr
  refine ⟨u 2,e,he,?_⟩
  have hs := σtwo he
  rw [←hb] at hs
  have hz : b 2 / 2 = h - (u 2:ℝ)/2 := by norm_num [b,Nat.factorial];ring
  rwa [hz] at hs

variable {h : ℝ} {z : ℤ} {e : ℕ → ℤ}
theorem Digits.int (hd : Digits h z e) {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : ℤ, n.factorial*h - (u:ℝ) = σ e n := by
  induction n,hn using Nat.le_induction with
  | base =>
    have hz := hd.2.unique (σtwo hd.1)
    refine ⟨z,?_⟩
    rw [show Nat.factorial 2=2 by decide,Nat.cast_ofNat]
    linarith
  | succ n hn ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨((n:ℤ)+1)*u+e (n+1),?_⟩
    rw [Nat.factorial_succ]
    push_cast
    rw [eq_sub_iff_add_eq.mpr (σstep hd.1 hn),←hu]
    ring

theorem Digits.mirror (hd : Digits h z e) :
    F (X+h)+F (X-h) = 2*S := by
  rw [mirror_iff]
  intro n hn
  obtain ⟨u,hu⟩ := hd.int hn
  exact notbad.mpr ⟨u,by rw [hu];exact σbound hd.1 hn⟩

theorem ternary (h : ℝ) :
    F (X+h)+F (X-h) = 2*S ↔ ∃ z e, Digits h z e :=
  ⟨make_digits,fun ⟨_,_,hd⟩ => hd.mirror⟩

#print axioms notbad
#print axioms make_digits
#print axioms Digits.int
#print axioms ternary
end
end E68.Mirror
