import ContactClear
import ContactSign

/-! 同时让模数外的公因数三重，并把实区间扩大到足以取整。 -/
namespace Erdos1107.Contact
open Nat

def Thick (n F G : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ G → ¬p ∣ n → p^3 ∣ F ∧ p^3 ∣ G

lemma grow {n N F G : ℕ} (hn : 0<n) (hg : 0<G) :
    ∃ t : ℕ, 0<t ∧ t.Coprime n ∧ 4*(N*t) ≤ G*t^6 ∧ Thick n (F*t^5) (G*t^6) := by
  let t := Flex.out G n*(1+4*N*n)
  have ho := Flex.out_pos hg n
  have ht : 0<t := by unfold t;positivity
  have hu : (1+4*N*n).Coprime n := by
    rw [←ZMod.isUnit_iff_coprime]
    simp
  refine ⟨t,ht,(Flex.out_coprime _ _).mul_left hu,?_,?_⟩
  · have h : 4*N ≤ t := calc
      _ ≤ 4*N*n := Nat.le_mul_of_pos_right _ hn
      _ ≤ 1+4*N*n := Nat.le_add_left _ _
      _ ≤ t := Nat.le_mul_of_pos_left _ ho
    calc
      _ = 4*N*t := by ring
      _ ≤ t*t := Nat.mul_le_mul_right t h
      _ = t^2 := by ring
      _ ≤ t^6 := Nat.pow_le_pow_right ht (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hg
  intro p hp hd he
  have hpt : p ∣ t := by
    rcases hp.dvd_mul.mp hd with h|h
    · exact dvd_mul_of_dvd_left (Flex.in_out hp hg h he) _
    exact hp.dvd_of_dvd_pow h
  have h3 := pow_dvd_pow_of_dvd hpt 3
  exact ⟨dvd_mul_of_dvd_right (h3.trans (Nat.pow_dvd_pow _ (by decide : 3≤5))) _,
    dvd_mul_of_dvd_right (h3.trans (Nat.pow_dvd_pow _ (by decide : 3≤6))) _⟩

structure Scale (n m E N F G' : ℕ) (k b : ℚ) : Prop where
  pos : 0<N
  unit : N.Coprime n
  clean : Clean k b m E N
  left : P m k b*(N:ℚ)^5=F
  right : Q m k b*(N:ℚ)^6=G'
  wide : 4*N≤G'
  thick : Thick n F G'

lemma choose_scale {n m E : ℕ} {k b : ℚ} (hn : 0<n) (hm : 0<m) (hs : Signs k b)
    (hc : Fits n (Clean k b m E)) : ∃ N F G', Scale n m E N F G' k b := by
  obtain ⟨N,hN,uN,h⟩ := hc
  have h' := h N (dvd_refl N)
  have hp : 0<P m k b := mul_pos (mul_pos_of_neg_of_neg (by simpa using hm) hs.k1) hs.lp
  have hg : 0<Q m k b := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (by exact_mod_cast hm) hs.k1) hs.gn
  obtain ⟨F,_,hf⟩ := (h'.pb.powers (r:=5) (by decide)).pos (by positivity)
  obtain ⟨G',hG,hg'⟩ := (h'.gb.powers (r:=6) (by decide)).pos (by positivity)
  obtain ⟨t,ht,ut,hw,hd⟩ := grow (N:=N) (F:=F) hn hG
  refine ⟨N*t,F*t^5,G'*t^6,by positivity,uN.mul_left ut,h _ (dvd_mul_right _ _),?_,?_,hw,hd⟩
  · rw [Nat.cast_mul,mul_pow,←mul_assoc,hf];push_cast;rfl
  · rw [Nat.cast_mul,mul_pow,←mul_assoc,hg'];push_cast;rfl

lemma choose_U {n N : ℕ} {w : ZMod n} (hn : 0<n) (hw : IsUnit w) (hc : N.Coprime n) :
    ∃ U : ℕ, w*(N:ZMod n)*U= -1 := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨(-(w*(N:ZMod n))⁻¹).val,?_⟩
  rw [ZMod.natCast_zmod_val,mul_neg,ZMod.mul_inv_of_unit _
      (hw.mul ((ZMod.isUnit_iff_coprime _ _).mpr hc))]

lemma Scale.left_unit {n m E N F G' U : ℕ} {k b : ℚ} {w l g : ZMod n}
    (s : Scale n m E N F G' k b) (hU : w*(N:ZMod n)*U= -1)
    (hp : Red n (P m k b) l) (hg : Red n (Q m k b) g)
    (hu : IsUnit (w*l-g)) : (F+G'*U).Coprime n := by
  have hN := (ZMod.isUnit_iff_coprime _ _).mpr s.unit
  have ef : (F:ZMod n)=l*N^5 := (Red.nat F).unique (s.left ▸ hp.mul ((Red.nat N).pow 5))
  have eg : (G':ZMod n)=g*N^6 := (Red.nat G').unique (s.right ▸ hg.mul ((Red.nat N).pow 6))
  have eq : ((F:ZMod n)+G'*U)*w=(w*l-g)*N^5 := by
    rw [ef,eg]
    linear_combination g*(N:ZMod n)^5*hU
  rw [←ZMod.isUnit_iff_coprime,Nat.cast_add,Nat.cast_mul]
  exact isUnit_of_mul_isUnit_left (eq.symm ▸ hu.mul (hN.pow 5))

#print axioms grow
#print axioms choose_scale
#print axioms choose_U
#print axioms Scale.left_unit
end Erdos1107.Contact
