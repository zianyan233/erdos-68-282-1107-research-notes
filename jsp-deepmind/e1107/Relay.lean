import Greedy
/-! 低位的 CRT 分流与定长构造。 -/
namespace Erdos1107.Window
open Nat

theorem digit {S T : ℕ} (h : S.Coprime T) (ht : 0<T) (n : ℕ) :
    ∃ A, A<T ∧ S*A ≡ n [MOD T] := by
  obtain ⟨x,hx,he⟩ := Nat.chineseRemainder h 0 n
  obtain ⟨a,ha⟩ := modEq_zero_iff_dvd.mp hx
  rw [ha] at he
  exact ⟨a%T, Nat.mod_lt _ ht, ((mod_modEq a T).mul_left S).trans he⟩

theorem relay {r n : ℕ} (hn : 2*30^r ≤ n) :
    ∃ A B C : ℕ, A<5^r ∧ B<3^r ∧ C≤n ∧ n=6^r*A+10^r*B+15^r*C := by
  obtain ⟨A,ha,ea⟩ := digit ((by decide : Nat.Coprime 6 5).pow r r)
    (Nat.pow_pos (by decide)) n
  obtain ⟨B,hb,eb⟩ := digit ((by decide : Nat.Coprime 10 3).pow r r)
    (Nat.pow_pos (by decide)) n
  have la : 6^r*A < 30^r := by
    rw [show (30:ℕ) = 6*5 by decide, mul_pow]
    exact Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))
  have lb : 10^r*B < 30^r := by
    rw [show (30:ℕ) = 10*3 by decide,mul_pow]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide))
  have le : 6^r*A + 10^r*B ≤ n := by omega
  have ea' : 10^r*B ≡ 0 [MOD 5^r] :=
    modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _)
  have eb' : 6^r*A ≡ 0 [MOD 3^r] :=
    modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _)
  have da : 5^r ∣ n-(6^r*A+10^r*B) :=
    (modEq_iff_dvd' le).mp (by simpa using ea.add ea')
  have db : 3^r ∣ n-(6^r*A+10^r*B) :=
    (modEq_iff_dvd' le).mp (by simpa using eb'.add eb)
  have d := ((by decide : Nat.Coprime 5 3).pow r r).mul_dvd_of_dvd_of_dvd da db
  rw [← mul_pow, show (5:ℕ)*3=15 by decide] at d
  obtain ⟨C,hC⟩ := d
  have lC := Nat.le_mul_of_pos_left C (show 0<15^r from Nat.pow_pos (by decide))
  exact ⟨A,B,C,ha,hb,by omega,by omega⟩

theorem two_channels {S T g r n : ℕ} (h : S.Coprime T) (ht : 0<T)
    (hn : (S*T)^r ≤ n) :
    ∃ A B, A<T^r ∧ T^r*B ≤ n ∧ g^r*n=(g*S)^r*A+(g*T)^r*B := by
  obtain ⟨A,ha,ea⟩ := digit (h.pow r r) (Nat.pow_pos ht) n
  rw [mul_pow] at hn
  have le : S^r*A ≤ n := (Nat.mul_le_mul_left _ ha.le).trans hn
  obtain ⟨B,hB⟩ := (modEq_iff_dvd' le).mp ea
  refine ⟨A,B,by exact ha,by omega,?_⟩
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc,← mul_add,Nat.add_comm (S^r*A)]
  exact congrArg (g^r * ·) (by omega)

theorem fixed_window (E K : ℕ) (hK : 0<K) :
    ∃ R, ∀ r ≥ R, ∀ n, 2*30^r ≤ n → n ≤ E^r →
      Paid r n (r/K) ∧ SumOfRPowerful r n := by
  let D := E+5
  let H := D^(6*K)
  have hd : 0<D := by unfold D; omega
  have hh : 0<H := Nat.pow_pos hd
  obtain ⟨a,pa,na⟩ := net_of_pair (p:=2) (q:=3) (S:=6) (by decide) (by decide)
    (by decide) (by decide) (by decide) hh
  obtain ⟨b,pb,nb⟩ := net_of_pair (p:=2) (q:=5) (S:=10) (by decide) (by decide)
    (by decide) (by decide) (by decide) hh
  obtain ⟨c,pc,nc⟩ := net_of_pair (p:=3) (q:=5) (S:=15) (by decide) (by decide)
    (by decide) (by decide) (by decide) hh
  refine ⟨2*((3+a+b+c)*K),?_⟩
  intro r hr n hn he
  let j := r/(6*K)+1
  have hj : D^r ≤ H^j := by
    unfold H
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_mul_div_succ r (Nat.mul_pos (by decide : 0<6) hK)).le
  obtain ⟨A,B,C,ha,hb,hc,eq⟩ := relay hn
  have hA : A ≤ H^j := ha.le.trans ((Nat.pow_le_pow_left (by unfold D; omega) _).trans hj)
  have hB : B ≤ H^j := hb.le.trans ((Nat.pow_le_pow_left (by unfold D; omega) _).trans hj)
  have hC : C ≤ H^j :=
    hc.trans (he.trans ((Nat.pow_le_pow_left (by unfold D; omega) _).trans hj))
  have h := ((na.greedy (by decide) hh pa r j A hA).add
    (nb.greedy (by decide) hh pb r j B hB)).add (nc.greedy (by decide) hh pc r j C hC)
  rw [← eq] at h
  have hp : Paid r n (r/K) := by
    refine h.mono ((Nat.le_div_iff_mul_le hK).mpr ?_)
    have l := Nat.mul_div_le r (6*K)
    have e : 2*((j+a+(j+b)+(j+c))*K)=6*K*(r/(6*K))+2*((3+a+b+c)*K) := by
      unfold j
      ring
    omega
  exact ⟨hp,hp.goal ((Nat.div_le_self _ _).trans (Nat.le_succ _))⟩

#print axioms relay
#print axioms two_channels
#print axioms fixed_window
end Erdos1107.Window
