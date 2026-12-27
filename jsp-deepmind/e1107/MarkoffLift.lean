import MarkoffStep
/-! 放大参数可以是任意大的 p 幂；每次约去一层，保留原目标。 -/
namespace Erdos1107.Descent

def Seed (p n d : ℤ) :=
  ∃ A B C : ℤ, tight (p*d) A ∧ tight (p*d) B ∧ tight (p*d) C ∧
    3*form (p*d) A B C = (16*n-p^3)*d^3

theorem reducible {p H A B C : ℤ} {k : ℕ}
    (hp : Prime p) (hp2 : 2 < p) (he : H=p^k) (hH : 0 < H)
    (ha : tight H A) (hb : tight H B) (hc : tight H C)
    (hf : form H A B C < H^3) (hd : H*p ∣ form H A B C) :
    ∃ X Y Z, tight H X ∧ tight H Y ∧ tight H Z ∧ form H X Y Z = form H A B C ∧
      p ∣ X ∧ p ∣ Y ∧ p ∣ Z := by
  by_cases da : p ∣ A
  · by_cases db : p ∣ B
    · by_cases dc : p ∣ C
      · exact ⟨A,B,C,ha,hb,hc,rfl,da,db,dc⟩
      · have e : form H C A B = form H A B C := by unfold form;ring
        obtain ⟨X,hX,hf',h⟩ := pivot hp hp2 he hH hc ha hb dc (e.trans_lt hf) (e.symm ▸ hd)
        exact ⟨X,A,B,hX,ha,hb,hf'.trans e,h⟩
    · have e : form H B A C = form H A B C := by unfold form;ring
      obtain ⟨X,hX,hf',h⟩ := pivot hp hp2 he hH hb ha hc db (e.trans_lt hf) (e.symm ▸ hd)
      exact ⟨X,A,C,hX,ha,hc,hf'.trans e,h⟩
  · obtain ⟨X,hX,hf',h⟩ := pivot hp hp2 he hH ha hb hc da hf hd
    exact ⟨X,B,C,hX,hb,hc,hf',h⟩

theorem cancel_tight {p d a : ℤ} (hp : 0<p)
    (h : tight (p*(p*d)) (p*a)) : tight (p*d) a := by
  refine ⟨?_,(mul_lt_mul_iff_right₀ hp).mp h.2.1,Int.Odd.of_mul_right h.2.2⟩
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [mul_neg]
  exact h.1

theorem divide {p n d : ℤ} (hp : 0<p) {a b c : ℤ}
    (ha : tight (p*(p*d)) (p*a)) (hb : tight (p*(p*d)) (p*b))
    (hc : tight (p*(p*d)) (p*c))
    (he : 3*form (p*(p*d)) (p*a) (p*b) (p*c) = (16*n-p^3)*(p*d)^3) :
    Seed p n d := by
  refine ⟨a,b,c,cancel_tight hp ha,cancel_tight hp hb,cancel_tight hp hc,?_⟩
  apply mul_left_cancel₀ (show p^3≠0 by positivity)
  unfold form at he ⊢
  linear_combination he

theorem drop {p n : ℤ} {k : ℕ} (hp : Prime p) (hp3 : 3 < p)
    (hn : 9*n<p^3) (hs : Seed p n (p^(k+1))) : Seed p n (p^k) := by
  obtain ⟨A,B,C,ha,hb,hc,e⟩ := hs
  have hp0 : 0<p := by omega
  have he : p*p^(k+1) = p^(k+2) := (pow_succ' ..).symm
  have hd : p*p^(k+1)*p ∣ form (p*p^(k+1)) A B C := by
    have hw : p^(k+3) ∣ 3*form (p*p^(k+1)) A B C := by
      rw [e,←pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
    have h3 : ¬ p ∣ 3 := fun h => (not_le.mpr hp3) (Int.le_of_dvd (by decide) h)
    have hh := hp.pow_dvd_of_dvd_mul_left _ h3 hw
    rwa [show p*p^(k+1)*p=p^(k+3) by rw [he,←pow_succ]]
  have hf : form (p*p^(k+1)) A B C < (p*p^(k+1))^3 := by
    have h : 16*n-p^3 < 3*p^3 := by nlinarith only [hn,show 0 < p^3 by positivity]
    rw [mul_pow]
    linarith only [e,mul_lt_mul_of_pos_right h (by positivity : 0 < (p^(k+1))^3)]
  obtain ⟨X,Y,Z,hX,hY,hZ,hf',⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ :=
    reducible hp (by omega) he (by positivity) ha hb hc hf hd
  rw [←hf',pow_succ' p k] at e
  rw [pow_succ' p k] at hX hY hZ
  exact divide hp0 hX hY hZ e

theorem land {p n : ℤ} (hp : Prime p) (hp3 : 3 < p)
    (hn : 9*n<p^3) {k : ℕ} (hs : Seed p n (p^k)) : Seed p n 1 := by
  induction k with
  | zero => simpa using hs
  | succ k ih => exact ih (drop hp hp3 hn hs)

#print axioms reducible
#print axioms divide
#print axioms drop
#print axioms land
end Erdos1107.Descent
