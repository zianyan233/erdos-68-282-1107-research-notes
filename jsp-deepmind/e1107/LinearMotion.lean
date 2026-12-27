import LinearPair
/-! AX：在仿射直线靶的保持阶数变形中，非常伸缩活动需达到全部次数等式。
  只规定横向一阶数据的次数、重根接触和总和；不引入几何公理。 -/
namespace Erdos1107.Poly
open Polynomial UniqueFactorizationMonoid EuclideanDomain
variable {K : Type*} [Field K] {f g h u v w : K[X]}

noncomputable def motion (f g h u v w : K[X]) :=
   f*(derivative g*w-derivative h*v) +
   g*(derivative h*u-derivative f*w) +
   h*(derivative f*v-derivative g*u)

lemma reduce_motion (s : f+g+h=X) (ds : u+v+w=0) :
    motion f g h u v w = (derivative g*X-g)*w-(derivative h*X-h)*v := by
  have e : derivative f+derivative g+derivative h=1 := by
    rw [←map_add,←map_add,s,derivative_X]
  unfold motion
  rw [show derivative f=1-derivative g-derivative h by rw [←e]; ring,
      show u=0-v-w by rw [←ds]; ring, ←s]
  ring

lemma upper_motion (s : f+g+h=X) (ds : u+v+w=0)
    (hg : v.natDegree ≤ g.natDegree) (hh : w.natDegree ≤ h.natDegree) :
    (motion f g h u v w).natDegree ≤ g.natDegree+h.natDegree := by
  rw [reduce_motion s ds]
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (low_diff g) hh))
    (natDegree_mul_le.trans ((Nat.add_le_add (low_diff h) hg).trans_eq (Nat.add_comm _ _)))

lemma top (g : K[X]) (n : ℕ) :
    (derivative g*X-g).coeff n = g.coeff n * ((n:K)-1) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_sub,coeff_mul_X,coeff_derivative,Nat.cast_succ]; ring

variable [DecidableEq K]
lemma contact (hu : divRadical f ∣ u) (hv : divRadical g ∣ v) (hw : divRadical h ∣ w) :
    divRadical f*divRadical g*divRadical h ∣ motion f g h u v w := by
  have hf := divRadical_dvd_derivative f
  have hg := divRadical_dvd_derivative g
  have hh := divRadical_dvd_derivative h
  have aux (a b c x y z q r : K[X])
      (ha : a∣x) (hb : b∣y) (hc : c∣z) (hd : c∣q) (he : b∣r) :
      a*b*c ∣ x*(y*z-q*r) := by
    rw [mul_assoc]
    exact mul_dvd_mul ha (dvd_sub (mul_dvd_mul hb hc)
      (by rw [mul_comm b c]; exact mul_dvd_mul hd he))
  apply dvd_add
  · apply dvd_add
    · exact aux _ _ _ _ _ _ _ _ (divRadical_dvd_self f) hg hw hh hv
    · rw [show divRadical f * divRadical g * divRadical h =
             divRadical g * divRadical h * divRadical f by ring]
      exact aux _ _ _ _ _ _ _ _ (divRadical_dvd_self g) hh hu hf hw
  · rw [show divRadical f * divRadical g * divRadical h =
             divRadical h * divRadical f * divRadical g by ring]
    exact aux _ _ _ _ _ _ _ _ (divRadical_dvd_self h) hf hv hg hu

theorem required (s : f+g+h=X) (ds : u+v+w=0) (f0 : f≠0) (g0 : g≠0) (h0 : h≠0)
    (sf : three f) (sg : three g) (sh : three h)
    (hu : divRadical f ∣ u) (hv : divRadical g ∣ v) (hw : divRadical h ∣ w)
    (hg : v.natDegree ≤ g.natDegree) (hh : w.natDegree ≤ h.natDegree)
    (fg : g.natDegree ≤ f.natDegree) (fh : h.natDegree ≤ f.natDegree)
    (hm : motion f g h u v w ≠ 0) :
    f.natDegree=g.natDegree ∧ f.natDegree=h.natDegree ∧
    2*f.natDegree=3*(divRadical f).natDegree ∧
    2*g.natDegree=3*(divRadical g).natDegree ∧
    2*h.natDegree=3*(divRadical h).natDegree ∧
    g.leadingCoeff * w.coeff f.natDegree ≠ h.leadingCoeff * v.coeff f.natDegree := by
  have h1 := bound_rad sf f0
  have h2 := bound_rad sg g0
  have h3 := bound_rad sh h0
  have h4 := upper_motion s ds hg hh
  have h5 := natDegree_le_of_dvd (contact hu hv hw) hm
  rw [natDegree_mul (mul_ne_zero (divRadical_ne_zero f0) (divRadical_ne_zero g0))
    (divRadical_ne_zero h0),natDegree_mul (divRadical_ne_zero f0) (divRadical_ne_zero g0)] at h5
  have eg : f.natDegree=g.natDegree := by omega
  have eh : f.natDegree=h.natDegree := by omega
  refine ⟨eg,eh,by omega,by omega,by omega,?_⟩
  have he : (motion f g h u v w).natDegree=f.natDegree+f.natDegree := by omega
  have hc : (motion f g h u v w).coeff (f.natDegree+f.natDegree) ≠ 0 := by
    rw [←he,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hm
  rw [reduce_motion s ds,coeff_sub,
      coeff_mul_add_eq_of_natDegree_le ((low_diff g).trans fg) (hh.trans fh),
      coeff_mul_add_eq_of_natDegree_le ((low_diff h).trans fh) (hg.trans fg),
      top,top, show g.coeff f.natDegree=g.leadingCoeff by rw [eg, coeff_natDegree],
      show h.coeff f.natDegree=h.leadingCoeff by rw [eh, coeff_natDegree]] at hc
  intro eq
  apply hc
  rw [mul_right_comm,mul_right_comm h.leadingCoeff,eq,sub_self]

#print axioms reduce_motion
#print axioms contact
#print axioms required
end Erdos1107.Poly
