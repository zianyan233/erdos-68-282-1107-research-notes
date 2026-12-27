import PrismConn
namespace E68.Prism.Conn
open E68.Coupled Finset Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] {S : Conn ι} {v : ι → ℚ} {Q R : Row ι} {n : ℕ}

def dark (S : Conn ι) (v : ι → ℚ) (Q : Row ι) (n : ℕ) :=
  ∀ j < n, test v (tower S Q j) = 0

theorem tower_at (S : Conn ι) (Q : Row ι) (m n : ℕ) :
    tower S (tower S Q m) n = tower S Q (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,ih,←tower];rfl

theorem dark_more :
    dark S v Q (n+1) ↔ test v Q = 0 ∧ dark S v (flow S Q) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    change test v (tower S (tower S Q 1) j) = 0
    rw [tower_at]; exact h _ (by omega)
  · rintro ⟨h1,h2⟩ j hj
    cases j with
    | zero => exact h1
    | succ j =>
      rw [ Nat.add_comm j 1,←tower_at]
      exact h2 j (by omega)

theorem dark.smaller (h : dark S v Q n) {m : ℕ} (hm : m ≤ n) : dark S v Q m :=
  fun i hi => h i (hi.trans_le hm)

theorem dark.add (h : dark S v Q n) (he : dark S v R n) : dark S v (Q+R) n := by
  induction n generalizing Q R with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [dark_more] at h he ⊢
    rw [test_add,flow_add,h.1,he.1,add_zero]
    exact ⟨rfl,ih h.2 he.2⟩

theorem dark.scale (h : dark S v Q n) (f : Poly) : dark S v (f • Q) n := by
  induction n generalizing Q f with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [dark_more,test_scale,flow_scale,(dark_more.mp h).1,mul_zero]
    exact ⟨rfl,(ih (h.smaller (by omega)) _).add (ih (dark_more.mp h).2 _)⟩

theorem dark.sigma {α : Type} {f : α → Row ι}
    (s : Finset α) (h : ∀ i, dark S v (f i) n) :
    dark S v (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    have h0 : ∀ j, tower S (0:Row ι) j = 0 := by
      intro j;induction j with
      | zero => rfl
      | succ j ih => rw [tower,ih];exact map_zero S.op
    intro i _
    rw [h0];simp [test]
  | insert i s hi ih =>
    rw [sum_insert hi];exact (h i).add ih

theorem dark.power (h : dark S v (((X - C (1:ℚ))^n : Poly) • Q) (n+1)) :
    test v Q = 0 := by
  induction n generalizing Q with
  | zero =>
    rw [pow_zero,one_smul] at h
    exact (dark_more.mp h).1
  | succ n ih =>
    have h1 := (dark_more.mp h).2
    let R := (X * C ((n:ℚ)+1)) • Q + (X-C (1:ℚ)) • flow S Q
    have he : flow S (((X - C (1:ℚ))^(n+1) : Poly) • Q) =
        ((X-C (1:ℚ))^n:Poly) • R := by
      rw [flow_scale,derivative_pow_succ,derivative_X_sub_C,pow_succ]
      unfold R
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he] at h1
    have hr := ih h1
    simp only [R,test_add,test_scale,eval_mul,eval_X,eval_sub,eval_C,sub_self,
      one_mul,zero_mul,add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left (by positivity)

theorem dark.peel {f : Poly} {L D : ℕ} (hf : f ≠ 0)
    (ha : f.natDegree ≤ D) (he : (X:Poly)^L ∣ f)
    (h : dark S v (f • Q) (D-L+1)) : test v Q = 0 := by
  obtain ⟨g,hg⟩ := he
  have hn : g ≠ 0 := fun ht => hf (by rw [hg,ht,mul_zero])
  have hb : L + g.natDegree ≤ D := by
    rwa [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at ha
  obtain ⟨a,hga,hna⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 1
  have hle := natDegree_le_of_dvd (g.pow_rootMultiplicity_dvd 1) hn
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hle
  have hx := h.smaller (show g.rootMultiplicity 1 + 1 ≤ D-L+1 by omega)
  have hid : f = (X-C (1:ℚ))^(g.rootMultiplicity 1) * (X^L*a) := by
    rw [hg,←mul_assoc,mul_comm _ ((X:Poly)^L),mul_assoc,←hga]
  rw [hid,mul_smul] at hx
  have hy := hx.power
  rw [test_scale,eval_mul,eval_pow,eval_X,one_pow,one_mul] at hy
  rw [dvd_iff_isRoot,IsRoot] at hna
  exact (mul_eq_zero.mp hy).resolve_left hna


variable {L N r : ℕ} {P : Row ι} {G : ι → Series}
theorem det_quiet {U : Fin r → Row ι} {J : Fin r → ι}
    (he : Fintype.card ι = r) (b : ι) (hb : PowerSeries.coeff 0 (G b) ≠ 0)
    (hq : ∀ i, quiet (jet G (U i)) L) : X^L ∣ (cut U J).det := by
  classical
  let E : Row ι := fun i => if i=b then 1 else 0
  have h1 : jet G E = G b := by
    rw [jet,sum_eq_single_of_mem b (mem_univ b)]
    · simp [E]
    · intro j _ hj;simp [E,hj]
  obtain ⟨c,hc⟩ := (all_good he U J E).clear
  have hh : quiet (((cut U J).det:Series)*G b) L := by
    intro n hn
    have ha := congrArg (jet G) hc
    rw [jet_scale,h1,jet_sum] at ha
    rw [ha,map_sum]
    refine sum_eq_zero ?_
    intro i _
    rw [jet_scale]
    exact PowerSeries.coeff_mul_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast hn) (PowerSeries.nat_le_order _ _ (hq i)))
  have ht := PowerSeries.nat_le_order _ L hh
  have ho : (G b).order = 0 := by
    have hm := PowerSeries.order_le 0 hb
    simpa using hm
  rw [PowerSeries.order_mul,ho,add_zero] at ht
  rw [X_pow_dvd_iff]
  intro n hn
  rw [←Polynomial.coeff_coe]
  exact PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hn) ht)
  
theorem span_test (he : Fintype.card ι = r) (hg : solves S G) (b : ι) (hb : PowerSeries.coeff 0 (G b) ≠ 0)
    (hd : ∀ i, (P i).natDegree ≤ N) (h : quiet (jet G P) L)
    (hh : full S P r) {v : ι → ℚ} (hv : dark S v P (r + (cost N r - L))) :
    v = 0 := by
  classical
  obtain ⟨J,hJ⟩ := hh
  have ha := det_deg S hd J
  have hd0 := det_quiet (U:=basis S P r) (J:=J) he b hb
    (fun i => quiet_tower hg h (r-(i.val+1)))
  have h1 (i : Fin r) : dark S v (basis S P r i) (cost N r - L + 1) := by
    intro m hm
    rw [basis,tower_at]
    exact hv _ (by omega)
  funext i
  let E : Row ι := fun j => if j=i then 1 else 0
  obtain ⟨c,hc⟩ := (all_good he (basis S P r) J E).clear
  have h2 : dark S v ((cut (basis S P r) J).det • E) (cost N r - L + 1) := by
    rw [hc]
    exact dark.sigma univ (fun j => (h1 j).scale (c j))
  have ht := dark.peel hJ ha hd0 h2
  rw [test,sum_eq_single_of_mem i (mem_univ i)] at ht
  · simpa [E] using ht
  · intro j _ hj;simp [E,hj]

#print axioms span_test
end
end E68.Prism.Conn
