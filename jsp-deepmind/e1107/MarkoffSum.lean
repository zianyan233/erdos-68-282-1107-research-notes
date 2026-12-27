import MarkoffLift
import MarkoffCone
import MarkoffParity
/-! 对纯四立方根和保持的 p 幂放大，是精确等价而非仅蕴含。 -/
namespace Erdos1107.Descent

def FourAt (s n : ℕ) : Prop :=
  ∃ a b c d : ℕ, a+b+c+d=s ∧ a^3+b^3+c^3+d^3=n

theorem FourAt.original {s n : ℕ} (h : FourAt s n) : SumOfRPowerful 3 n := by
  obtain ⟨a,b,c,d,_,he⟩ := h
  refine ⟨[a^3,b^3,c^3,d^3],by simp,?_,by simpa only [List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.add_assoc] using he⟩
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> exact full_pow _ _

theorem bounds {H A B C : ℤ} (hH : 0 < H) (ha : -H≤A ∧ A≤H)
    (hf : form H A B C < H^3) : -H<A ∧ A<H := by
  have e : H*form H A B C = (H*A)^2+(H*B+A*C)^2+C^2*(H-A)*(H+A) := by
    unfold form
    ring
  have he : (H*A)^2 < H^4 := by
    have h0 := mul_nonneg (mul_nonneg (sq_nonneg C) (sub_nonneg.mpr ha.2))
      (show 0 ≤ H+A by linarith only [ha.1])
    linarith only [e,h0,sq_nonneg (H*B+A*C),mul_lt_mul_of_pos_left hf hH]
  constructor
  · exact lt_of_le_of_ne ha.1 (by intro h;rw [←h] at he;nlinarith only [he])
  · exact lt_of_le_of_ne ha.2 (by intro h;rw [h] at he;nlinarith only [he])

theorem extract {p n m : ℤ} (hp : 0 < p) (hm : 0<m) (ho : Odd (p*m))
    (hn : 9*n<p^3) {a b c d : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hs : a+b+c+d=p*m) (he : a^3+b^3+c^3+d^3=n*m^3) : Seed p n m := by
  let A := a+b-c-d
  let B := a-b+c-d
  let C := a-b-c+d
  have eq : 3*form (p*m) A B C = (16*n-p^3)*m^3 := by
    rw [show (16*n-p^3)*m^3=16*(n*m^3)-(p*m)^3 by ring,←hs,←he]
    unfold form A B C
    ring
  have hf : form (p*m) A B C < (p*m)^3 := by
    have h : 16*n-p^3 < 3*p^3 := by nlinarith only [hn,show 0 < p^3 by positivity]
    rw [mul_pow]
    linarith only [eq,mul_lt_mul_of_pos_right h (by positivity : 0<m^3)]
  have h0 := mul_pos hp hm
  have h1 := bounds h0 (A:=A) (by unfold A;omega) hf
  have h2 := bounds h0 (A:=B) (B:=A) (C:=C) (by unfold B;omega)
    (by unfold form at hf ⊢;linarith only [hf])
  have h3 := bounds h0 (A:=C) (B:=A) (C:=B) (by unfold C;omega)
    (by unfold form at hf ⊢;linarith only [hf])
  rw [Int.odd_iff] at ho
  exact ⟨A,B,C,⟨h1.1,h1.2,by rw [Int.odd_iff];unfold A;omega⟩,
    ⟨h2.1,h2.2,by rw [Int.odd_iff];unfold B;omega⟩,
    ⟨h3.1,h3.2,by rw [Int.odd_iff];unfold C;omega⟩,eq⟩

theorem get_seed {p n k : ℕ} (hp : p.Prime) (h3 : 3<p) (hn : 9*n<p^3)
    (hs : FourAt (p*p^k) (n*(p^k)^3)) : Seed p n ((p:ℤ)^k) := by
  obtain ⟨a,b,c,d,h1,h2⟩ := hs
  have ho : Odd (p:ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
  exact extract (by omega) (pow_pos (by omega) _) (ho.mul ho.pow)
    (by exact_mod_cast hn) (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    (Int.natCast_nonneg c) (Int.natCast_nonneg d)
    (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem from_seed {p n k : ℕ} (hp : p.Prime) (h3 : 3<p) (hn : 9*n<p^3)
    (hs : Seed p n ((p:ℤ)^k)) :
    ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a+b+c+d=p ∧ a^3+b^3+c^3+d^3=n := by
  have hn' : 9*(n:ℤ)<(p:ℤ)^3 := by exact_mod_cast hn
  have ho : Odd (p:ℤ) := by exact_mod_cast hp.odd_of_ne_two (by omega)
  obtain ⟨A,B,C,ha,hb,hc,he⟩ := land (Nat.prime_iff_prime_int.mp hp) (by omega) hn' hs
  simp only [one_pow,mul_one] at ha hb hc he
  have h := positive_cone (by omega) ha hb hc (by linarith only [hn',he])
  obtain ⟨a,b,c,d,pa,pb,pc,pd,he1,he2⟩ := inverse ho ha.2.2 hb.2.2 hc.2.2 he h
  refine ⟨a.toNat,b.toNat,c.toNat,d.toNat,by omega,by omega,by omega,by omega,by omega,?_⟩
  have hnat : (a.toNat:ℤ)=a := by omega
  have hn2 : (b.toNat:ℤ)=b := by omega
  have hn3 : (c.toNat:ℤ)=c := by omega
  have hn4 : (d.toNat:ℤ)=d := by omega
  apply Int.ofNat_inj.mp
  push_cast
  rwa [hnat,hn2,hn3,hn4]

theorem amplification {p n : ℕ} (hp : p.Prime) (h3 : 3<p) (hn : 9*n<p^3) (k : ℕ) :
    FourAt (p*p^k) (n*(p^k)^3) ↔ FourAt p n := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,_,_,_,_,e,f⟩ := from_seed hp h3 hn (get_seed hp h3 hn h)
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,he,hf⟩
    refine ⟨a*p^k,b*p^k,c*p^k,d*p^k,?_,?_⟩
    · rw [←add_mul,←add_mul,←add_mul,he]
    · rw [mul_pow,mul_pow,mul_pow,mul_pow,←add_mul,←add_mul,←add_mul,hf]

theorem original_of_lift {p n k : ℕ} (hp : p.Prime) (h3 : 3<p) (hn : 9*n<p^3)
    (h : FourAt (p*p^k) (n*(p^k)^3)) : SumOfRPowerful 3 n :=
  ((amplification hp h3 hn k).mp h).original

#print axioms extract
#print axioms get_seed
#print axioms from_seed
#print axioms amplification
#print axioms original_of_lift
end Erdos1107.Descent
