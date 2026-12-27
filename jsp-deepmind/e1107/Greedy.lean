import Mesh
/-! 对数网格的整数化贪心。 -/
namespace Erdos1107.Window
open Nat

def Net (S H W : ℕ) : Prop :=
  ∀ m, W ≤ m → ∃ z, Smooth S z ∧ z ≤ m ∧ (m-z)*H < m

private lemma bern {P Q : ℕ} (h : Q < P) (e : ℕ) :
    (Q+e)*Q^e ≤ Q*P^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      _ = (Q+e)*Q^e*Q + Q*Q^e := by ring
      _ ≤ (Q+e)*Q^e*Q + (Q+e)*Q^e :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
      _ = (Q+e)*Q^e*(Q+1) := by ring
      _ ≤ Q*P^e*P := Nat.mul_le_mul ih h
      _ = Q*P^(e+1) := by ring

theorem build_net {S H p P Q : ℕ} (hp : 1 < p) (hs : p ∣ S)
    (hP : Smooth S P) (hQ : Smooth S Q) (h : Q<P) (hgap : H*P < (H+1)*Q) :
    Net S H (Q^(p*Q)) := by
  let e := p*Q
  let W := Q^e
  have hq := hQ.1
  have hp0 : 0<p := by omega
  have hw : 0<W := Nat.pow_pos hq
  have hg : p*W ≤ P^e := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [← mul_assoc,mul_comm Q p]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left e Q)) (bern h e)
  intro m hm
  change W ≤ m at hm
  let b := log p (m/W)
  have hb : 0<m/W := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hm)
  have h0 : p^b*W ≤ m := (Nat.le_div_iff_mul_le hw).mp (pow_log_le_self p hb.ne')
  have h1 : m < p^b*P^e := by
    have h' := (Nat.div_lt_iff_lt_mul hw).mp (lt_pow_succ_log_self hp (m/W))
    rw [_root_.pow_succ,mul_assoc] at h'
    exact lt_of_lt_of_le h' (Nat.mul_le_mul_left _ hg)
  let z := fun i => p^b*P^i*Q^(e-i)
  have hz0 : z 0 ≤ m := by simpa [z,W] using h0
  let t := Nat.findGreatest (fun i => z i ≤ m) e
  have ht : z t ≤ m := Nat.findGreatest_spec (P:=fun i => z i ≤ m) (Nat.zero_le e) hz0
  have hte : t ≤ e := Nat.findGreatest_le (P:=fun i => z i ≤ m) e
  have hlt : t < e := by
    refine lt_of_le_of_ne hte ?_
    intro he
    rw [he] at ht
    exact (not_le_of_gt h1) (by simpa [z] using ht)
  have hnext : m < z (t+1) := by
    by_contra! hn
    have ht' : t+1 ≤ t := Nat.le_findGreatest (P:=fun i => z i ≤ m) hlt hn
    omega
  have he : Q*z (t+1)=P*z t := by
    dsimp only [z]
    rw [show e-t=e-(t+1)+1 by omega, _root_.pow_succ Q]
    ring
  have hbound : H*m < (H+1)*z t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    calc
      _ ≤ H*(Q*z (t+1)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnext.le)
      _ = (H*P)*z t := by rw [he,mul_assoc]
      _ < (H+1)*Q*z t := Nat.mul_lt_mul_of_pos_right hgap
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp0) (Nat.pow_pos hP.1)) (Nat.pow_pos hq))
      _ = _ := by ring
  refine ⟨z t,(((Smooth.of_dvd hp0 hs).pow _).mul (hP.pow _)).mul (hQ.pow _),ht,?_⟩
  rw [Nat.add_mul,one_mul] at hbound
  rw [mul_comm, Nat.mul_sub]
  omega

theorem net_of_pair {S p q H : ℕ} (hp : 1 < p) (hq : q.Prime) (hne : ¬ q ∣ p)
    (hs : p ∣ S) (hs' : q ∣ S) (hH : 0 < H) : ∃ W, 0<W ∧ Net S H W := by
  obtain ⟨P,Q,hP,hQ,h,g⟩ := close_ratio hp hq hne hs hs' hH
  exact ⟨_, Nat.pow_pos hQ.1, build_net hp hs hP hQ h g⟩

def Paid (r n L : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ L ∧ (∀ x ∈ s, 0<x ∧ Full r x) ∧ s.sum=n

lemma Paid.add {r n m L J : ℕ} (hn : Paid r n L) (hm : Paid r m J) : Paid r (n+m) (L+J) := by
  obtain ⟨s,hs,hf,rfl⟩ := hn
  obtain ⟨t,ht,hg,rfl⟩ := hm
  refine ⟨s++t,by simpa using Nat.add_le_add hs ht,?_,by simp⟩
  exact fun x h => (List.mem_append.mp h).elim (hf x) (hg x)

lemma Paid.mono {r n L J : ℕ} (hn : Paid r n L) (h : L ≤ J) : Paid r n J := by
  obtain ⟨s,hs,hf,he⟩ := hn
  exact ⟨s,hs.trans h,hf,he⟩

lemma Paid.goal {r n L : ℕ} (hn : Paid r n L) (h : L ≤ r+1) : SumOfRPowerful r n := by
  obtain ⟨s,hs,hf,he⟩ := hn
  exact ⟨s,hs.trans h,fun x hx => (hf x hx).2,he⟩

theorem Net.greedy {S H W : ℕ} (hn : Net S H W) (hs : 0<S) (hH : 0<H)
    (hw : 0<W) (r j m : ℕ) (hm : m ≤ H^j) : Paid r (S^r*m) (j+W) := by
  induction j generalizing m with
  | zero =>
    refine ⟨List.replicate m (S^r),by simp only [List.length_replicate]; rw [pow_zero] at hm; omega,
      ?_,by simp [mul_comm]⟩
    intro x hx
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact ⟨Nat.pow_pos hs,full_pow _ _⟩
  | succ j ih =>
    by_cases h : m < W
    · refine ⟨List.replicate m (S^r), by simp only [List.length_replicate]; omega, ?_,
        by simp [mul_comm]⟩
      intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact ⟨Nat.pow_pos hs,full_pow _ _⟩
    obtain ⟨z,hz,hle,hmz⟩ := hn m (by omega)
    rw [_root_.pow_succ] at hm
    have h' := Nat.le_of_mul_le_mul_right (hmz.le.trans hm) hH
    obtain ⟨s,hL,hF,hE⟩ := ih (m-z) h'
    refine ⟨S^r*z :: s,by simp only [List.length_cons]; omega,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Nat.mul_pos (Nat.pow_pos hs) hz.1,hz.full r⟩
      · exact hF x hx
    · rw [List.sum_cons,hE,← mul_add,Nat.add_sub_of_le hle]

#print axioms net_of_pair
#print axioms Net.greedy
end Erdos1107.Window
