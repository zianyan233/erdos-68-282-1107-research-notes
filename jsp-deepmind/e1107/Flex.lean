import SieveBound

/-! AI：三根可调正恒等式及两个算术量的同余。 -/
namespace Erdos1107.Flex
open Nat Finset

def b (j : ℕ) := 3*j+1
def F (j : ℕ) := 81*j^6+243*j^5+315*j^4+225*j^3+93*j^2+21*j+2
def S (j : ℕ) := 6*b j*(b j+1)*j*(j+1)*(2*j+1)

theorem linear_family (j k v : ℕ) :
    ((b j:ℤ)+1)*(4*(v:ℤ)^2+2*j*k*v-(j:ℤ)^2*(k:ℤ)^2)^3+
       (((2*(j:ℤ)+1)^2*k^2+2*(2*(j:ℤ)+1)*k*v-4*(v:ℤ)^2)^3)+
       (b j:ℤ)*(((j:ℤ)+1)^2*k^2-2*((j:ℤ)+1)*k*v-4*(v:ℤ)^2)^3 =
      (k:ℤ)^5*((F j:ℤ)*k+(S j:ℤ)*v) := by
  unfold S F b
  push_cast
  ring

lemma F0 (j : ℕ) : F j = 2+j*(81*j^5+243*j^4+315*j^3+225*j^2+93*j+21) := by
  unfold F; ring

lemma F1 (j : ℕ) : F j = 2+(j+1)*(81*j^5+162*j^4+153*j^3+72*j^2+21*j) := by
  unfold F; ring

lemma F2 (j : ℕ) : 64*F j+1=(2*j+1)*(2592*j^5+6480*j^4+6840*j^3+3780*j^2+1086*j+129) := by
  unfold F; ring

lemma F3 (j : ℕ) : F j = 2+3*(27*j^6+81*j^5+105*j^4+75*j^3+31*j^2+7*j) := by
  unfold F; ring

theorem coprime_part {p j : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (h1 : ¬p ∣ b j) (h2 : ¬p ∣ b j + 1) (hs : p ∣ S j) : ¬ p ∣ F j := by
  have h : ¬ p ∣ 2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  intro hf
  unfold S at hs
  simp only [hp.dvd_mul] at hs
  rcases hs with ((((h6|ha)|hb)|hj)|hj)|hj
  · have h3 := (hp.dvd_mul.mp (show p ∣ 2*3 from h6)).resolve_left h
    rw [F3] at hf
    exact h ((Nat.dvd_add_left (dvd_mul_of_dvd_left h3 _)).mp hf)
  · exact h1 ha
  · exact h2 hb
  · rw [F0] at hf
    exact h ((Nat.dvd_add_left (dvd_mul_of_dvd_left hj _)).mp hf)
  · rw [F1] at hf
    exact h ((Nat.dvd_add_left (dvd_mul_of_dvd_left hj _)).mp hf)
  · have h' : p ∣ 64*F j+1 := by rw [F2]; exact dvd_mul_of_dvd_left hj _
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hf _)).mp h')

lemma Fcongr {j u : ℕ} (e : j ≡ u [MOD 8]) : F j ≡ F u [MOD 8] := by
  unfold F
  have h1 := ((e.pow 6).mul_left 81).add ((e.pow 5).mul_left 243)
  have h2 := (h1.add ((e.pow 4).mul_left 315)).add ((e.pow 3).mul_left 225)
  exact ((h2.add ((e.pow 2).mul_left 93)).add (e.mul_left 21)).add_right 2

lemma S8 {j : ℕ} (hj : j%2=1) : 8 ∣ S j := by
  obtain ⟨d,hd⟩ := (show 2 ∣ b j by unfold b; omega)
  obtain ⟨u,hu⟩ := (show 2 ∣ j+1 by omega)
  unfold S
  rw [hd,hu]
  exact ⟨3*d*(2*d+1)*j*u*(2*j+1),by ring⟩

lemma bprime {j : ℕ} (hj : j%2=1) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p ∣ b j+1 ∧ p ∣ S j := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (show b j+1≠1 by unfold b; omega)
  have hp5 : 5≤p := by
    unfold b at hd
    have hp2 := hp.two_le
    have ne4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    by_contra! h
    rcases (show p=2∨p=3 by omega) with rfl|rfl <;> omega
  refine ⟨p,hp,hp5,hd,?_⟩
  unfold S
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _

#print axioms linear_family
#print axioms coprime_part
#print axioms S8
#print axioms bprime
end Erdos1107.Flex
