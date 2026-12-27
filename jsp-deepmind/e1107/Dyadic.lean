import Binary

namespace Erdos1107
open Nat

/-- 基列表 bs 对应的固定型的真实自然数取值；系数是基的 r+1 次方。 -/
def Diag (r : ℕ) : List ℕ → ℕ → Prop
  | [],m => m = 0
  | b::bs,m => ∃ x v : ℕ, Diag r bs v ∧ m = v + b^(r+1)*x^r

lemma diag_zero (r : ℕ) (hr : r>0) (bs : List ℕ) : Diag r bs 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ⟨0,0,ih,by simp [zero_pow hr.ne']⟩

lemma diag_full {r : ℕ} (bs : List ℕ) {m : ℕ} (h : Diag r bs m) :
    ∃ s : List ℕ, s.length = bs.length ∧ (∀ z ∈ s, Full r z) ∧ s.sum = m := by
  induction bs generalizing m with
  | nil => exact ⟨[],rfl,by simp,Eq.symm h⟩
  | cons b bs ih =>
    obtain ⟨x,v,hv,rfl⟩ := h
    obtain ⟨s,hs,hf,he⟩ := ih hv
    refine ⟨b^(r+1)*x^r::s,by simp [hs],?_,by simp [he,add_comm]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact full_mul (full_of_le_full r _ (Nat.le_succ _) (full_pow b (r+1))) (full_pow x r)
    · exact hf z h'

/-- 一个区间内每个正数在模 4r 下可用原始解命中，并留下可动的单位项。 -/
def Span (r : ℕ) (bs : List ℕ) (L : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ L → ∃ t c : ℕ, c ≡ 1 [MOD 2] ∧
    t+c ≡ n [MOD 4*r] ∧ ∀ x, Diag r bs (t+c*x^r)

lemma span_add {r b L : ℕ} {bs : List ℕ} (hr : 0 < r)
    (s : Span r bs L) (hb : b ≤ L+1)
    (ho : b^(r+1) ≡ 1 [MOD 2]) (he : b^(r+1) ≡ b [MOD 4*r]) :
    Span r (b::bs) (L+b) := by
  intro n hn hle
  by_cases h : n ≤ L
  · obtain ⟨t,c,hc,ht,hx⟩ := s n hn h
    refine ⟨t,c,hc,ht,fun x => ⟨0,_,hx x,?_⟩⟩
    simp [zero_pow hr.ne']
  · have hnb : b ≤ n := by omega
    have hm : n-b ≤ L := by omega
    obtain ⟨m, hdm, hem⟩ : ∃ m, Diag r bs m ∧ m ≡ n-b [MOD 4*r] := by
      by_cases h0 : n=b
      · exact ⟨0,diag_zero r hr _,by rw [h0, Nat.sub_self]⟩
      obtain ⟨t,c,_,ht,hx⟩ := s (n-b) (by omega) hm
      exact ⟨t+c, by simpa using hx 1, ht⟩
    exact ⟨m,b^(r+1),ho, (hem.add he).trans (by rw [Nat.sub_add_cancel hnb]),
      fun x => ⟨x,m,hdm,rfl⟩⟩

lemma span_ones {r : ℕ} (hr : r>0) (j : ℕ) : Span r (List.replicate j 1) j := by
  induction j with
  | zero => intro n hn hm; omega
  | succ j ih =>
    rw [List.replicate_succ]
    exact span_add hr ih (by omega) (by rw [one_pow]) (by rw [one_pow])

lemma span_odd {k b L : ℕ} {bs : List ℕ} (s : Span (2^(k+2)) bs L)
    (hb : b ≤ L+1) (ho : b%2=1) :
    Span (2^(k+2)) (b::bs) (L+b) := by
  refine span_add (Nat.pow_pos (by decide)) s hb ?_ ?_
  · have e : b ≡ 1 [MOD 2] := ho
    simpa only [one_pow] using e.pow (2^(k+2)+1)
  · have e := binary_res k b
    rw [ho] at e
    rw [_root_.pow_succ b (2^(k+2))]
    simpa only [one_mul] using e.mul_right b

def dyadicBases (r : ℕ) : List ℕ :=
  (2*r-1)::(r+1)::(r-1)::List.replicate (r-2) 1

lemma dyadic_span (k : ℕ) : Span (2^(k+2)) (dyadicBases (2^(k+2))) (4*2^(k+2)) := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  have he : r%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+2 ≠ 0))
  have s0 := span_ones (show 0<r by omega) (r-2)
  have s1 := span_odd (k:=k) (b:=r-1) s0 (by omega) (by omega)
  have s2 := span_odd (k:=k) (b:=r+1) s1 (by omega) (by omega)
  have s3 := span_odd (k:=k) (b:=2*r-1) s2 (by omega) (by omega)
  intro n hn hle
  change n ≤ 4*r at hle
  exact s3 n hn (by omega)

/-- 二进制单位方向的有限差分。 -/
lemma pow_jump (e u x : ℕ) (hx : x ≡ 1 [MOD 2]) :
    ∃ w : ℕ, w ≡ 1 [MOD 2] ∧
       (x+4*u)^(2^e) = x^(2^e) + (4*2^e*u)*w := by
  induction e with
  | zero => exact ⟨1,ModEq.rfl,by simp⟩
  | succ e ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨x^(2^e)*w + 2*2^e*u*w^2,?_,?_⟩
    · have hz : 2*2^e*u*w^2 ≡ 0 [MOD 2] :=
        modEq_zero_iff_dvd.mpr (by rw [mul_assoc, mul_assoc]; exact Nat.dvd_mul_right _ _)
      simpa only [one_pow,one_mul,add_zero] using (((hx.pow (2^e)).mul hw).add hz)
    · rw [_root_.pow_succ 2 e, pow_mul (x+4*u), pow_mul x, h]
      ring

lemma lift_bit {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a ≡ b [MOD m*2] ∨ a+m ≡ b [MOD m*2] := by
  have ea : a ≡ a%m [MOD m*2] ∨ a ≡ a%m+m [MOD m*2] := by
    rcases Nat.mod_two_eq_zero_or_one (a/m) with e|e
    · left
      have g : a/m ≡ 0 [MOD 2] := e
      simpa only [Nat.mod_add_div, mul_zero, add_zero] using (g.mul_left' m).add_left (a%m)
    · right
      have g : a/m ≡ 1 [MOD 2] := e
      simpa only [Nat.mod_add_div, mul_one] using (g.mul_left' m).add_left (a%m)
  have eb : b ≡ b%m [MOD m*2] ∨ b ≡ b%m+m [MOD m*2] := by
    rcases Nat.mod_two_eq_zero_or_one (b/m) with e|e
    · left
      have g : b/m ≡ 0 [MOD 2] := e
      simpa only [Nat.mod_add_div, mul_zero, add_zero] using (g.mul_left' m).add_left (b%m)
    · right
      have g : b/m ≡ 1 [MOD 2] := e
      simpa only [Nat.mod_add_div, mul_one] using (g.mul_left' m).add_left (b%m)
  change a%m=b%m at h
  rw [h] at ea
  rcases ea with ea|ea <;> rcases eb with eb|eb
  · exact Or.inl (ea.trans eb.symm)
  · exact Or.inr ((ea.add_right m).trans eb.symm)
  · right
    apply (ea.add_right m).trans
    rw [add_assoc,← mul_two]
    exact Nat.add_modEq_right.trans eb.symm
  · exact Or.inl (ea.trans eb.symm)

lemma lift_jump (e t c n j : ℕ) (hc : c ≡ 1 [MOD 2]) (h : t+c ≡ n [MOD 4*2^e]) :
    ∃ x : ℕ, x ≡ 1 [MOD 2] ∧ t+c*x^(2^e) ≡ n [MOD 4*2^e*2^j] := by
  induction j with
  | zero => exact ⟨1,ModEq.rfl,by simpa using h⟩
  | succ j ih =>
    obtain ⟨x,hx,he⟩ := ih
    rw [_root_.pow_succ 2 j,←mul_assoc]
    rcases lift_bit he with H|H
    · exact ⟨x,hx,H⟩
    obtain ⟨w,hw,hw'⟩ := pow_jump e (2^j) x hx
    refine ⟨x+4*2^j,?_,?_⟩
    · have hh : 4*2^j ≡ 0 [MOD 2] :=
        modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) _)
      simpa only [add_zero] using hx.add hh
    · rw [hw',mul_add,←add_assoc, mul_left_comm c (4*2^e*2^j) w]
      have hh : c*w ≡ 1 [MOD 2] := by simpa only [one_mul] using hc.mul hw
      have ht := hh.mul_left' (4*2^e*2^j)
      rw [mul_one] at ht
      exact (ht.add_left _).trans H

/-- 三个固定扭曲达到所有二进制目标；原题为整数等式，非此同余式。 -/
theorem three_twists_suffice_dyadic (k n j : ℕ) :
    let r := 2^(k+2)
    ∃ m, Diag r (dyadicBases r) m ∧ SumOfRPowerful r m ∧ m ≡ n [MOD 2^j] := by
  let r := 2^(k+2)
  have hr : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k+2 by omega)
  obtain ⟨N,hN,hNr,e⟩ := small_rep (show 0<4*r by omega) n
  obtain ⟨t,c,hc,ht,hd⟩ := dyadic_span k N hN hNr
  obtain ⟨x,_,he⟩ := lift_jump (k+2) t c n j hc (ht.trans e)
  obtain ⟨s,hs,hf,hv⟩ := diag_full _ (hd x)
  refine ⟨_,hd x,⟨s,?_,hf,hv⟩,he.of_dvd (Nat.dvd_mul_left _ _)⟩
  change s.length = (dyadicBases r).length at hs
  change s.length ≤ r+1
  simp only [dyadicBases,List.length_cons,List.length_replicate] at hs
  omega

#print axioms dyadic_span
#print axioms three_twists_suffice_dyadic
end Erdos1107
