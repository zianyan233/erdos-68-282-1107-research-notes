import FlowIntegral
import SharedWindow

/-! 任意 r 的有理正权、非负节点、精确 r 次 ⇒ 原定义的统一逐点定理。 -/
namespace Erdos1107.Flow
open NodeFour Shared

def unitRow (r : ℕ) (v : ℚ×ℚ) := ((r:ℚ)+1)*v.2 / (v.1.den:ℚ)^r

def scaleRow (r D : ℕ) (v : ℚ×ℚ) : Node :=
  ⟨(D/(unitRow r v).den)*(unitRow r v).num.toNat,v.1.den,v.1.num.toNat⟩

lemma weighted {r D : ℕ} {v : ℚ×ℚ} (hd : 0<D) (hx : 0≤v.1) (hw : 0<v.2)
    (hu : (unitRow r v).den ∣ D) :
    0 < (scaleRow r D v).c ∧ ∀ x t : ℕ,
      ((scaleRow r D v).term r x t:ℚ) =
      (D:ℚ)*((r:ℚ)+1)*(v.2*((x:ℚ)+v.1*t)^r) := by
  have h := Rat.den_pos v.1
  have hp : 0<unitRow r v := by unfold unitRow;positivity
  have hj := Rat.num_pos.mpr hp
  have he := Rat.num_nonneg.mpr hx
  obtain ⟨k,hk⟩ := hu
  have hk' : 0<k := Nat.pos_of_ne_zero fun e => by simp [hk,e] at hd
  have ha : ((scaleRow r D v).c:ℚ)=(D:ℚ)*unitRow r v := by
    unfold scaleRow
    dsimp only
    rw [hk,Nat.mul_div_cancel_left _ (Rat.den_pos _),Nat.cast_mul,Nat.cast_mul,
      mul_comm ((unitRow r v).den:ℚ),mul_assoc,Rat.den_mul_eq_num,
      ←Int.toNat_of_nonneg hj.le,Int.cast_natCast,Int.toNat_natCast]
  constructor
  · change 0 < (D/_)*_
    rw [hk,Nat.mul_div_cancel_left _ (Rat.den_pos _)]
    exact Nat.mul_pos hk' (by omega)
  intro x t
  simp only [Node.term,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ha]
  simp only [scaleRow]
  have hn : (v.1.num.toNat:ℚ)=(v.1.den:ℚ)*v.1 := by
    rw [Rat.den_mul_eq_num,←Int.toNat_of_nonneg he,Int.cast_natCast,Int.toNat_natCast]
  rw [hn,show (v.1.den:ℚ)*(x:ℚ)+v.1.den*v.1*t=v.1.den*((x:ℚ)+v.1*t) by ring,mul_pow]
  unfold unitRow
  have hd' : (v.1.den:ℚ) ≠ 0 := by positivity
  field_simp

lemma scaledSum (L : List (ℚ×ℚ)) (r D : ℕ)
    (h : ∀ v ∈ L, ∀ x t : ℕ, ((scaleRow r D v).term r x t:ℚ) =
      (D:ℚ)*((r:ℚ)+1)*(v.2*((x:ℚ)+v.1*t)^r)) (x t : ℕ) :
    ((((L.map (scaleRow r D)).map (fun n => n.term r x t)).sum:ℕ):ℚ) =
      (D:ℚ)*((r:ℚ)+1)*mass L r x t := by
  induction L with
  | nil => simp [mass]
  | cons v L ih =>
    have h' := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    unfold mass at *
    rw [List.map_cons,List.map_cons,List.sum_cons,Nat.cast_add,h' ,
      h v (List.mem_cons_self ..),List.map_cons,List.sum_cons]
    ring

theorem makeRule {r : ℕ} {L : List (ℚ×ℚ)} (hl : L.length < r)
    (h : ∀ v ∈ L, 0≤v.1 ∧ 0<v.2) (eq : ∀ i, i≤r → seq L i=1/((i:ℚ)+1)) :
    ∃ c : Rule r, c.rows.length=L.length := by
  let D := (L.map fun v => (unitRow r v).den).prod
  have hd : 0<D := by
    apply List.prod_pos
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact Rat.den_pos _
  have hw (v) (h' : v ∈ L) := weighted (r:=r) hd (h v h').1 (h v h').2
    (List.dvd_prod (List.mem_map.mpr ⟨v,h',rfl⟩))
  let s := L.map (scaleRow r D)
  let C := (s.map Node.c).prod
  have hv (n : Node) (hn : n ∈ s) : 0<n.l ∧ 0<n.c := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact ⟨Rat.den_pos _,(hw v hv).1⟩
  have hc : 0<C := by
    apply List.prod_pos
    intro a ha
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    exact (hv n hn).2
  have hs : s.length=L.length := List.length_map _
  refine ⟨⟨D,C,s,hd,hc,hs.trans_lt hl,?_,?_⟩,hs⟩
  · intro n hn
    exact ⟨(hv n hn).1,(hv n hn).2,List.dvd_prod (List.mem_map.mpr ⟨n,hn,rfl⟩)⟩
  intro x t
  unfold s
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_add,scaledSum L r D (fun v hv => (hw v hv).2),
    exact_integral eq]
  ring

theorem quantified {r : ℕ} (hr : 0<r) {L : List (ℚ×ℚ)} (hl : L.length < r)
    (h : ∀ v ∈ L, 0≤v.1 ∧ 0<v.2) (eq : ∀ i, i≤r → seq L i=1/((i:ℚ)+1)) :
    ∃ K : ℕ, ∀ m H : ℕ, 0<m → K*m^(3*r)<H → SumOfRPowerful r (m*H^(r+1)) := by
  obtain ⟨c,_⟩ := makeRule hl h eq
  exact ⟨c.bound,fun _ _ hm hh => c.original hr hm hh⟩

#print axioms weighted
#print axioms scaledSum
#print axioms makeRule
#print axioms quantified
end Erdos1107.Flow
