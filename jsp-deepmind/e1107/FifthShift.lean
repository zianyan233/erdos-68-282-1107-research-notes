import ReturnKernel

/-! AO：五次模数上的立方单位、逆立方导数和完全和中的平移消去。 -/
namespace Erdos1107.RootShift
open Finset

variable {p : ℕ} [Fact (Nat.Prime p)]
theorem fifth_cube (hp : p%3=2) :
    Function.Bijective (fun x : (ZMod (p^5))ˣ => x^3) := by
  have h : (Nat.card (ZMod (p^5))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
        Nat.totient_prime_pow_succ (Fact.out : p.Prime) 4]
    have h3 : Nat.Prime 3 := by decide
    rw [Nat.coprime_comm, h3.coprime_iff_not_dvd]
    intro e
    rcases h3.dvd_mul.mp e with e|e
    · have := h3.dvd_of_dvd_pow e
      omega
    · omega
  exact (powCoprime h).bijective

lemma linear {R : Type*} [CommRing R] {e : R} (he : e^2=0)
    {x u s : R} (h : 3*x^2*u=s) (j : R) :
    (x+e*j*u)^3 = x^3+e*j*s := by
  calc
    _ = x^3 + e*j*(3*x^2*u) + e^2*(3*x*j^2*u^2+e*j^3*u^3) := by ring
    _ = _ := by rw [he,h,zero_mul,add_zero]

omit [Fact (Nat.Prime p)] in
theorem fifth_linear {x u s : ZMod (p^5)} (h : 3*x^2*u=s) (j : ZMod (p^5)) :
    (x+(p:ZMod (p^5))^4*j*u)^3=x^3+(p:ZMod (p^5))^4*j*s := by
  have he : ((p:ZMod (p^5))^4)^2=0 := by
    rw [← pow_mul,show 4*2=5+3 by decide,pow_add,← Nat.cast_pow]
    rw [ZMod.natCast_self, zero_mul]
  exact linear he h j

theorem root_shift {x y : (ZMod (p^5))ˣ} (hp : p%3=2)
    {u s : ZMod (p^5)} (h : 3*(x : ZMod (p^5))^2*u=s) (j : ZMod (p^5))
    (hy : (y : ZMod (p^5))^3=(x : ZMod (p^5))^3+(p:ZMod (p^5))^4*j*s) :
    (y : ZMod (p^5))=(x : ZMod (p^5))+(p:ZMod (p^5))^4*j*u := by
  let w := (x : ZMod (p^5))+(p:ZMod (p^5))^4*j*u
  have hw : w^3 = (y : ZMod (p^5))^3 := (fifth_linear h j).trans hy.symm
  have he : IsUnit (w^3) := hw.symm ▸ (y.isUnit.pow 3)
  obtain ⟨z,hz⟩ := (isUnit_pow_iff (by decide : 3≠0)).mp he
  have hzy : z^3=y^3 := by
    apply Units.ext
    change (z : ZMod (p^5))^3=(y : ZMod (p^5))^3
    rw [hz,hw]
  have eq := (fifth_cube hp).injective hzy
  rw [← eq]
  exact hz

theorem cancel {q : ℕ} [NeZero q] (u v : ZMod q) (hu : u≠0) :
    ∑ j : ZMod q, ZMod.stdAddChar (v+j*u) = 0 := by
  simp_rw [AddChar.map_add_eq_mul]
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ite_eq_right hu, Nat.cast_zero, mul_zero]

#print axioms fifth_cube
#print axioms fifth_linear
#print axioms root_shift
#print axioms cancel
end Erdos1107.RootShift
