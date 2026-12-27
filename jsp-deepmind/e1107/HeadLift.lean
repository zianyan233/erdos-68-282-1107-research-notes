import HeadRows

/-! 以任意两互素三重数 a,b 为参数给出 (a²-3b²)H⁴ 的逐点窗。 -/
namespace Erdos1107.Heads
open Nat Template Quadrature Filter

lemma choose_j {y v : ℕ} (hy : 0<y) (hv : 0<v) (hc : y.Coprime v) :
    ∃ j, j<y*v ∧ v ∣ j ∧ y ∣ j+3 := by
  obtain ⟨z,hz⟩ := mod_compl hy 3 0
  obtain ⟨k,hk⟩ := solve_linear hc.symm z
  refine ⟨k%y*v,Nat.mul_lt_mul_of_pos_right (mod_lt _ hy) hv,dvd_mul_left _ _,?_⟩
  rw [mul_comm,add_comm]
  exact modEq_zero_iff_dvd.mp ((((mod_modEq k y).mul_left v).trans hk).add_left 3 |>.trans hz)

def cut (r b y : ℕ) := K r b*S r b (y*V r b)*W r b y^7

lemma lift {r b y H : ℕ} (hr : 0<r) (hb : 0<b) (hy : 0<y)
    (he : y+r^2=12*b^2) (fa : Full 3 (A r b)) (fb : Full 3 b)
    (hc : (A r b).Coprime b) (h2 : 2 ∣ A r b*b)
    (h3 : Coprime 3 (A r b*b)) (hH : cut r b y < H) :
    Flex.PositiveFour (M r b*H^4) := by
  obtain ⟨hv,hk,hs⟩ := invertible he hc h2 h3
  have pv : 0<V r b := by unfold V;positivity
  obtain ⟨j,hj,hd,hf⟩ := choose_j hy pv hv
  have hw : 0<W r b y := by unfold W A;positivity
  have hS : S r b j ≤ S r b (y*V r b) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hj.le) _
  have h : K r b*S r b j*W r b y^(2*3+1)<H :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) hH
  obtain ⟨w,i,pw,pi,hc',e⟩ := split_target (r:=3) hw (hk.mul_left (hs j hd hf)) h
  let t := K r b*w
  let u := j*t+y*V r b*i
  have pu : 0<u := by unfold u;positivity
  have pt : 0<t := by unfold t K D R L P Q;positivity
  have pl : 0<L r b := by unfold L;positivity
  have pa : 0<A r b := by unfold A;positivity
  have pp : 0<P r b := by unfold P;positivity
  have pq : 0<Q r b := by unfold Q;positivity
  have e' : H=3*L r b*Q r b*t+4*(A r b*b)*u := by
    rw [e];unfold u t S W;ring
  have hy' : y ∣ u+3*t := by
    rw [show u+3*t=(j+3)*t+y*V r b*i by unfold u;ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hv' : V r b ∣ u :=
    dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have fx : Full 3 (2*(A r b*b)) := plus_factor (full_mul fa fb) h2
  obtain ⟨f1,f2⟩ := two_tail (t:=t) (u:=u) rfl (j:=j) (i:=i) rfl fa fb hc'
  have p1 : 0<C₁ r b := by unfold C₁;positivity
  have p2 : 0<C₂ r b := by unfold C₂;positivity
  rw [e']
  refine ⟨_,_,_,_,?_,?_,?_,?_,?_,?_,f1,f2,four r b t u y w hb he rfl⟩
  · positivity
  · positivity
  · positivity
  · positivity
  · exact head fx hy'
  · exact head fx hv'

theorem family {a b : ℕ} (hb : 0<b) (hlo : 3*b<a) (hhi : a^2<6*a*b+3*b^2)
    (fa : Full 3 a) (fb : Full 3 b) (hc : a.Coprime b) (h2 : 2 ∣ a*b)
    (h3 : Coprime 3 (a*b)) :
    ∀ᶠ H in atTop, SumOfRPowerful 3 ((a^2-3*b^2)*H^4) := by
  obtain ⟨r,hr,rfl⟩ := (show ∃ r, 0<r ∧ a=r+3*b from ⟨a-3*b,by omega,by omega⟩)
  have hl : r^2<12*b^2 := by nlinarith
  obtain ⟨y,hy,he⟩ := (show ∃ y, 0<y ∧ y+r^2=12*b^2 from
    ⟨12*b^2-r^2,by omega,by omega⟩)
  rw [show (r+3*b)^2-3*b^2=M r b by
    rw [show (r+3*b)^2=M r b+3*b^2 by unfold M;ring];omega]
  filter_upwards [eventually_gt_atTop (cut r b y)] with H hH
  exact Flex.positive_goal (lift hr hb hy he fa fb hc h2 h3 hH)

#print axioms choose_j
#print axioms lift
#print axioms family
end Erdos1107.Heads
