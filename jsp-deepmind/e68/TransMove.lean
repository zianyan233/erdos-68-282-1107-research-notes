import TransUniform

namespace E68.Transfer
open E68.Differences E68.Quad E68.Stair
set_option maxHeartbeats 1250000

def digit (n b : ℕ) (x : ℤ) := ((b:ZMod (d n))⁻¹*(x:ZMod (d n))).val
def move (n a b : ℕ) (x : ℤ) := x + a * (digit n b x:ℤ)
def undo (n a b : ℕ) (x : ℤ) := x - a * (digit n (a+b) x:ℤ)

theorem digit_mod {n b : ℕ} (hn : 2 ≤ n) (hc : b.Coprime (d n)) (x : ℤ) :
    (b:ZMod (d n))*digit n b x = x := by
  have : NeZero (d n) := ⟨(dpos hn).ne'⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [digit,ZMod.natCast_zmod_val,←mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]

theorem digit_eq {n b r : ℕ} {x : ℤ} (hn : 2 ≤ n) (hc : b.Coprime (d n))
    (hr : r < d n) (he : (b:ZMod (d n))*r = x) : digit n b x = r := by
  have : NeZero (d n) := ⟨(dpos hn).ne'⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [digit,←he,←mul_assoc,ZMod.inv_mul_of_unit _ hu,one_mul,ZMod.val_natCast,Nat.mod_eq_of_lt hr]

theorem digit_lt {n : ℕ} (hn : 2 ≤ n) (b : ℕ) (x : ℤ) : digit n b x < d n := by
  have : NeZero (d n) := ⟨(dpos hn).ne'⟩
  exact ZMod.val_lt _

theorem perm {n a b : ℕ} (hn : 2 ≤ n) (hb : b.Coprime (d n)) (ha : (a+b).Coprime (d n)) :
    Function.Bijective (move n a b) := by
  have hl : Function.LeftInverse (undo n a b) (move n a b) := by
    intro x
    have hd : digit n (a+b) (move n a b x) = digit n b x := by
      apply digit_eq hn ha (digit_lt hn _ _)
      rw [move];push_cast
      rw [add_mul,digit_mod hn hb,add_comm]
    rw [undo,hd,move,add_sub_cancel_right]
  have hr : Function.RightInverse (undo n a b) (move n a b) := by
    intro x
    have hd : digit n b (undo n a b x) = digit n (a+b) x := by
      apply digit_eq hn hb (digit_lt hn _ _)
      rw [undo];push_cast
      have h := digit_mod hn ha x
      rw [Nat.cast_add,add_mul] at h
      exact eq_sub_of_add_eq (by rw [add_comm];exact h)
    rw [move,hd,undo,sub_add_cancel]
  exact ⟨hl.injective,hr.surjective⟩

theorem decomposition {n b : ℕ} (hn : 2 ≤ n) (hb : b.Coprime (d n)) (x : ℤ) :
    ∃ t : ℤ, x = d n*t + (b:ℤ)*digit n b x := by
  have hx : (d n:ℤ) ∣ x - (b:ℤ)*digit n b x := by
    rw [←CharP.intCast_eq_zero_iff (ZMod (d n)) (d n)]
    push_cast;rw [digit_mod hn hb,sub_self]
  obtain ⟨t,ht⟩ := hx
  exact ⟨t,sub_eq_iff_eq_add.mp ht⟩

theorem resid_eq {n : ℕ} (hn : 2 ≤ n) :
    resid (n-1) 0 = 1/(d n:ℝ) + resid n 0 := by
  rw [res_init,res_init,(Differences.shifted (by omega : 1 ≤ n-1)).tsum_eq_zero_add]
  congr 1
  · simp [d,Nat.cast_sub (Nat.factorial_pos n),show n-1+1=n by omega]
  · apply tsum_congr
    intro t;rw [show n-1+(t+1+1)=n+(t+1) by omega]

theorem identity {n b : ℕ} (hn : 2 ≤ n) (hb : b.Coprime (d n)) (a : ℕ) (x : ℤ) :
    ∃ t : ℤ, (x:ℝ)*resid (n-1) 0 - move n a b x*resid n 0 =
      t + ((b:ℝ)-a*c n)*digit n b x/d n := by
  obtain ⟨t,ht⟩ := decomposition hn hb x
  have ht' : (x:ℝ) = d n*(t:ℝ) + (b:ℝ)*digit n b x := by exact_mod_cast ht
  have h0 := dr hn
  refine ⟨t,?_⟩
  rw [resid_eq hn,move,cTail]
  push_cast;rw [ht'];field_simp;ring

theorem uniform_perm {n h : ℕ} (hn : 4^24 ≤ n) (hh : h+h ≤ n) (ho : Odd h) :
    ∃ a b k : ℕ, 1 ≤ k ∧ k ≤ 4*n ∧
    h.factorial*a ≤ (k+1)*((2*n+1)*4^n * n.factorial) ∧
    Function.Bijective (move n a b) ∧ ∀ x : ℤ, ∃ t : ℤ,
    let e := (x:ℝ)*resid (n-1) 0 - move n a b x*resid n 0 - t
    0 ≤ e ∧ h.factorial*e < 2*k+((k:ℝ)+1)*((2*n+1)*4^n) := by
  obtain ⟨a,b,k,hk,hk',hb,ha,hc,hp,he⟩ := Sharp.uniform hn hh ho
  have hn' : 2 ≤ n := by omega
  refine ⟨a,b,k,hk,hk',hc,perm hn' hb ha,?_⟩
  intro x
  obtain ⟨t,ht⟩ := identity hn' hb a x
  refine ⟨t,?_⟩
  dsimp only
  rw [ht,add_sub_cancel_left]
  have hd := dr hn'
  refine ⟨by positivity,lt_of_lt_of_le ?_ he⟩
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_lt_iff₀ hd]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast digit_lt hn' b x) hp

#print axioms perm
#print axioms identity
#print axioms uniform_perm
end E68.Transfer
