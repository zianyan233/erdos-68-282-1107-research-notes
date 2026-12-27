import FlexSelect
namespace Erdos1107.Flex
open Nat

def Test (j k l : ℕ) : Prop := 4*l^2 + 2*j*k*l ≤ j^2*k^2

lemma entrance (j k : ℕ) :
    ∃ l : ℕ, l≤j*k ∧ Test j k l ∧ ∀ v : ℕ, l<v → ¬Test j k v := by
  let _ : DecidablePred (Test j k) := fun _ => by unfold Test; infer_instance
  let l := Nat.findGreatest (Test j k) (j*k)
  have h : Test j k 0 := by unfold Test; simp
  refine ⟨l,Nat.findGreatest_le _, Nat.findGreatest_spec (Nat.zero_le _) h,?_⟩
  intro v hv h'
  have vb : v≤j*k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    unfold Test at h'
    rw [mul_pow];omega
  exact hv.not_ge (Nat.le_findGreatest vb h')

lemma arc_bounds {j k l v : ℕ} (hk : 0<k) (h : Test j k l)
    (hv : l<v) (hu : 10*(v-l) ≤ k) :
    2*(j+1)*k*v+4*v^2 < (j+1)^2*k^2 ∧
      4*v^2 < (2*j+1)^2*k^2+2*(2*j+1)*k*v := by
  unfold Test at h
  have hl : 2*l≤j*k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow,mul_pow]; norm_num; omega
  obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le hv.le
  have hu' : 10*u ≤ k := by omega
  have hu1 := Nat.mul_le_mul_right k hu'
  have hu2 := Nat.mul_le_mul_left (j*k) hu'
  have hu3 := Nat.mul_le_mul_right u hl
  have hl' := Nat.mul_le_mul_right k hl
  have huu := Nat.pow_le_pow_left hu' 2
  have kn := Nat.pow_pos (n:=2) hk
  have hmain : 2*(j+1)*k*v+4*v^2 < (j+1)^2*k^2 := by
    rw [he]
    nlinarith only [h,hu1,hu2,hu3,hl',huu,kn,Nat.zero_le (j*k^2)]
  have ht : (j+1)^2*k^2 ≤ (2*j+1)^2*k^2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  exact ⟨hmain,by omega⟩

def PositiveFour (n : ℕ) : Prop :=
  ∃ x y z t : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 0<t ∧ Full 3 x ∧ Full 3 y ∧ Full 3 z ∧ Full 3 t ∧
      x+y+z+t=n

theorem positive_goal {n : ℕ} (h : PositiveFour n) : SumOfRPowerful 3 n := by
  obtain ⟨x,y,z,t,_,_,_,_,hx,hy,hz,ht,e⟩ := h
  refine ⟨[x,y,z,t],by simp,?_,by simpa [add_assoc] using e⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> assumption

theorem assemble {j m H D A t v : ℕ} (hj : j%2=1) (ha : Avoid j m)
    (hH : 0<H) (hA : 0<A) (ht : 0<t)
    (hf : Full 3 (H^5*A*t^3))
    (hx : ¬Test j (H*D) v)
    (hz : 2*(j+1)*(H*D)*v+4*v^2 < (j+1)^2*(H*D)^2)
    (hy : 4*v^2 < (2*j+1)^2*(H*D)^2+2*(2*j+1)*(H*D)*v)
    (he : m = A*t^3 + w j m*D^5*(F j*(H*D)+S j*v)) : PositiveFour (H^5*m) := by
  let k := H*D
  let x := 4*v^2+2*j*k*v-j^2*k^2
  let y := (2*j+1)^2*k^2+2*(2*j+1)*k*v-4*v^2
  let z := (j+1)^2*k^2-2*(j+1)*k*v-4*v^2
  have hp : 0<j := by omega
  have hx' : j^2*k^2 < 4*v^2 + 2*j*k*v := not_le.mp hx
  have xp : 0<x := Nat.sub_pos_of_lt hx'
  have yp : 0<y := Nat.sub_pos_of_lt hy
  have zp : 0<z := by unfold z k; omega
  have zd : 2 ∣ z := by
    have ev : 2 ∣ (j+1)^2*k^2 :=
      dvd_mul_of_dvd_left (dvd_pow (show 2 ∣ j+1 by omega) (by decide : 2≠0)) _
    exact Nat.dvd_sub (Nat.dvd_sub ev (by rw [show 2*(j+1)*k*v=2*((j+1)*k*v) by ring];
                                           exact dvd_mul_right _ _))
      (dvd_mul_of_dvd_left (by decide : 2∣4) _)
  obtain ⟨fx,fy,fz⟩ := three_full hj ha x y z zd
  have wp := wpos hp m
  have bp : 0<b j := by unfold b;omega
  refine ⟨_,_,_,_,?_,?_,?_,?_,fx,fy,fz,hf,?_⟩
  · positivity
  · positivity
  · positivity
  · positivity
  have eq :
      (b j+1)*x^3+y^3+b j*z^3 = k^5*(F j*k+S j*v) := by
    have hz1 : 2*(j+1)*k*v ≤ (j+1)^2*k^2 := by unfold k; omega
    have hz2 : 4*v^2 ≤ (j+1)^2*k^2-2*(j+1)*k*v := by unfold k; omega
    apply Int.ofNat_inj.mp
    unfold x y z
    have hy2 : 4*v^2 ≤ (2*j+1)^2*k^2+2*(2*j+1)*k*v := hy.le
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hx'.le,
        Nat.cast_sub hy2,Nat.cast_sub hz2,Nat.cast_sub hz1]
    push_cast
    exact linear_family j k v
  calc
    _ = w j m*((b j+1)*x^3+y^3+b j*z^3)+H^5*A*t^3 := by ring
    _ = H^5*(A*t^3+w j m*D^5*(F j*(H*D)+S j*v)) := by rw [eq]; unfold k; ring
    _ = H^5*m := by rw [←he]

#print axioms entrance
#print axioms arc_bounds
#print axioms positive_goal
#print axioms assemble
end Erdos1107.Flex
