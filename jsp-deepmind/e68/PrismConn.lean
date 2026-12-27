import CoupledSpan
namespace E68.Prism.Conn
open E68.Coupled Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1700000
variable {ι : Type} [Fintype ι] {r : ℕ}

structure Conn (ι : Type) where
  op : Row ι →+ Row ι
  scale : ∀ (Q : Row ι) (d : Poly),
    op (d • Q) = (X * derivative d) • Q + d • op Q
  deg : ∀ {Q : Row ι} {N : ℕ}, (∀ i, (Q i).natDegree ≤ N) →
    ∀ j, (op Q j).natDegree ≤ N+1

def flow (S : Conn ι) (Q : Row ι) := S.op Q
theorem flow_sum (S : Conn ι) {α : Type} (s : Finset α) (Q : α → Row ι) :
    flow S (∑ i ∈ s, Q i) = ∑ i ∈ s, flow S (Q i) := map_sum S.op Q s
theorem flow_scale (S : Conn ι) (Q : Row ι) (d : Poly) :
    flow S (d • Q) = (X * derivative d) • Q + d • flow S Q := S.scale Q d
theorem flow_add (S : Conn ι) (Q R : Row ι) :
    flow S (Q+R) = flow S Q + flow S R := map_add S.op Q R
theorem flow_deg (S : Conn ι) {Q : Row ι} {N : ℕ} (h : ∀ i, (Q i).natDegree ≤ N)
    (j : ι) : (flow S Q j).natDegree ≤ N+1 := S.deg h j

theorem closed {U : Fin r → Row ι} {J : Fin r → ι} {Q : Row ι}
    {S : Conn ι} (h : good U J Q) (he : (cut U J).det ≠ 0)
    (hf : ∀ i, good U J (flow S (U i))) : good U J (flow S Q) := by
  obtain ⟨c,hc⟩ := h.clear
  have hk := congrArg (flow S) hc
  rw [flow_scale,flow_sum] at hk
  have ha : good U J (∑ i, flow S (c i • U i)) := by
    refine good.sigma univ ?_
    intro i
    rw [flow_scale]
    exact ((old U J i).scale _).add ((hf i).scale _)
  rw [←hk] at ha
  have h1 := ha.sub (h.scale (X * derivative (cut U J).det))
  rw [add_sub_cancel_left] at h1
  exact (good.scale_iff he).mp h1

def tower (S : Conn ι) (P : Row ι) : ℕ → Row ι
  | 0 => P
  | n+1 => flow S (tower S P n)

def basis (S : Conn ι) (P : Row ι) (r : ℕ) (i : Fin r) :=
  tower S P (r-(i.val+1))

def full (S : Conn ι) (P : Row ι) (r : ℕ) :=
  ∃ J : Fin r → ι, (cut (basis S P r) J).det ≠ 0

theorem tower_deg (S : Conn ι) {P : Row ι} {N : ℕ}
    (hp : ∀ j, (P j).natDegree ≤ N) (t : ℕ) (i : ι) :
    (tower S P t i).natDegree ≤ N+t := by
  induction t generalizing i with
  | zero => exact hp _
  | succ t ih => exact flow_deg S ih i

theorem det_deg (S : Conn ι) {P : Row ι} {N : ℕ}
    (hp : ∀ j, (P j).natDegree ≤ N) (J : Fin r → ι) :
    (cut (basis S P r) J).det.natDegree ≤ cost N r := by
  rw [←Matrix.det_transpose,det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  simp only [Matrix.transpose_apply,cut,Matrix.of_apply,basis]
  exact tower_deg S hp _ _

theorem basis_more (S : Conn ι) (P : Row ι) (r : ℕ) :
    basis S P (r+1) = Fin.cons (tower S P r) (basis S P r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [basis]

theorem old_or_next {S : Conn ι} {P : Row ι} (J : Fin r → ι)
    (h : ¬full S P (r+1)) {t : ℕ} (ht : t ≤ r) :
    good (basis S P r) J (tower S P t) := by
  rcases ht.eq_or_lt with he | hl
  · subst t
    intro a
    by_contra hd
    apply h
    refine ⟨Fin.cons a J,?_⟩
    rw [basis_more]
    exact hd
  · let i : Fin r := ⟨r-t-1,by omega⟩
    have hi : r-(i.val+1) = t := by unfold i;simp;omega
    have hx := old (basis S P r) J i
    unfold basis at hx ⊢
    rwa [hi] at hx

theorem full_zero (S : Conn ι) (P : Row ι) : full S P 0 := by
  refine ⟨Fin.elim0,?_⟩
  simp


def solves (S : Conn ι) (G : ι → Series) :=
  ∀ Q, jet G (flow S Q) = PowerSeries.X * PowerSeries.derivative (jet G Q)
theorem jet_flow {G : ι → Series} {S : Conn ι} (hg : solves S G) (Q : Row ι) (m : ℕ) :
    PowerSeries.coeff m (jet G (flow S Q)) = m * PowerSeries.coeff m (jet G Q) := by
  rw [hg Q,euler_coeff]
theorem quiet_tower {P : Row ι} {G : ι → Series} {S : Conn ι} {L : ℕ}
    (hg : solves S G) (h : quiet (jet G P) L) (m : ℕ) :
    quiet (jet G (tower S P m)) L := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro t ht
    rw [tower,jet_flow hg,ih t ht,mul_zero]


def detects (S : Conn ι) (N : ℕ) (G : ι → Series) :=
  ∀ (A : Row ι → Prop), (∀ Q, A Q → A (flow S Q)) →
  (∀ Q R, A Q → A R → A (Q+R)) → (∀ Q R, A Q → A R → A (Q-R)) →
  (∀ Q, A Q → ∀ d : Poly, A (d • Q)) → (∀ Q (d : Poly), d ≠ 0 → A (d • Q) → A Q) →
  ∀ P, A P → (∀ j, (P j).natDegree ≤ N) → P ≠ 0 →
    ∃ Q, A Q ∧ PowerSeries.coeff 0 (jet G Q) ≠ 0

theorem advance {P : Row ι} {G : ι → Series} {S : Conn ι} {L N : ℕ}
    (hg : solves S G) (hp : ∀ j, (P j).natDegree ≤ N)
    (hc : detects S N G) (hn : P ≠ 0) (h : quiet (jet G P) L) (hv : cost N r < L)
    (hf : full S P r) : full S P (r+1) := by
  obtain ⟨J,hJ⟩ := hf
  by_contra he
  have hF (i : Fin r) : good (basis S P r) J (flow S (basis S P r i)) := by
    show good (basis S P r) J (tower S P (r-(i.val+1)+1))
    exact old_or_next J he (by omega)
  have hd := (det_deg S hp J).trans_lt hv
  have hh (Q) (hq : good (basis S P r) J Q) : PowerSeries.coeff 0 (jet G Q) = 0 :=
    hq.const_zero hJ hd (fun i => quiet_tower hg h (r-(i.val+1)))
  have hP : good (basis S P r) J P := old_or_next J he (Nat.zero_le r)

  obtain ⟨Q,hQ,hne⟩ := hc (good (basis S P r) J) (fun _ hh => closed hh hJ hF)
    (fun _ _ hv hw => hv.add hw) (fun _ _ hv hw => hv.sub hw)
    (fun _ hv d => hv.scale d) (fun _ _ hd => (good.scale_iff hd).mp)
    P hP hp hn
  exact hne (hh Q hQ)

theorem multiplicity {P : Row ι} {G : ι → Series} {S : Conn ι} {L N : ℕ}
    (hg : solves S G) (hp : ∀ j, (P j).natDegree ≤ N)
    (hc : detects S N G) (hn : P ≠ 0) (h : quiet (jet G P) L) (hv : cost N r < L) :
    full S P (r+1) := by
  induction r with
  | zero => exact advance hg hp hc hn h hv (full_zero S P)
  | succ r ih =>
    exact advance hg hp hc hn h hv (ih ((cost_mono N (Nat.le_succ r)).trans_lt hv))

#print axioms multiplicity
end
end E68.Prism.Conn
