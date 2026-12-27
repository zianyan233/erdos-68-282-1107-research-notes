import Radix
/-! 重叠支撑的任意路 CRT：成本只按总位长计一次。 -/
namespace Erdos1107.Window
open Nat

def Packet (b k W : ℕ) := ∃ B, b≤B ∧ Alphabet W B k

structure Carrier (r b k L t G : ℕ) : Prop where
  pos : 0<G
  divides : G∣L
  supply : ∀ n j : ℕ, G^r ∣ n → t*L^r ≤ n → n < G^r*b^j →
    Paid r n (j+t*(k+1))

lemma Carrier.first {r b k L W : ℕ} (p : Packet b k W) (hw : W∣L) :
    Carrier r b k L 1 W := by
  obtain ⟨B,hle,h⟩ := p
  refine ⟨h.positive,hw,?_⟩
  intro n j hn _ hlt
  obtain ⟨m,rfl⟩ := hn
  have hm : m < b^j := Nat.lt_of_mul_lt_mul_left hlt
  exact (h.channel hle hm r).mono (by omega)

theorem Carrier.merge {r b k L t G W : ℕ} (d : Carrier r b k L t G)
    (p : Packet b k W) (hw : W∣L) (hb : 1<b) (hl : 0<L) :
    Carrier r b k L (t+1) (G.gcd W) := by
  obtain ⟨B,hle,h⟩ := p
  let g := G.gcd W
  have hg : 0<g := Nat.gcd_pos_of_pos_left W d.pos
  have dg : g∣G := Nat.gcd_dvd_left _ _
  have dw : g∣W := Nat.gcd_dvd_right _ _
  let T := G/g
  let S := W/g
  have hT : 0<T := Nat.div_pos (Nat.le_of_dvd d.pos dg) hg
  have hW : g*S=W := Nat.mul_div_cancel' dw
  have hG : g*T=G := Nat.mul_div_cancel' dg
  have hcop : S.Coprime T := (Nat.coprime_div_gcd_div_gcd hg).symm
  have lc : W*T = G.lcm W := by
    apply Nat.eq_of_mul_eq_mul_left hg
    change g*(W*T)=G.gcd W*G.lcm W
    rw [Nat.gcd_mul_lcm,← hG]
    ring
  have ltw : W*T≤L := lc.le.trans (Nat.le_of_dvd hl (Nat.lcm_dvd d.divides hw))
  refine ⟨hg,dg.trans d.divides,?_⟩
  intro n j hn hn0 hn1
  change g^r ∣ n at hn
  change n < g^r*b^j at hn1
  rw [Nat.succ_mul] at hn0
  obtain ⟨m,hm⟩ := hn
  obtain ⟨A,ha,he⟩ := digit (hcop.pow r r) (Nat.pow_pos hT) m
  have e := he.mul_left' (g^r)
  rw [← mul_assoc,← mul_pow,← mul_pow,hG,hW,← hm] at e
  have small : W^r*A ≤ L^r := by
    refine le_trans (Nat.mul_le_mul_left _ ha.le) ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ltw _
  have hd := (Nat.modEq_iff_dvd' (show W^r*A ≤ n by omega)).mp e
  let u := log b (T^r)
  have hu : b^u ≤ T^r := Nat.pow_log_le_self b (Nat.pow_pos hT).ne'
  have lu : T^r < b^(u+1) := Nat.lt_pow_succ_log_self hb _
  have lv : g^r*b^u ≤ G^r :=
    (Nat.mul_le_mul_left _ hu).trans (by rw [← mul_pow,hG])
  have Gsmall : G^r ≤ L^r := Nat.pow_le_pow_left (Nat.le_of_dvd hl d.divides) _
  have uj : u≤j := by
    by_contra! ne
    have e' := (Nat.mul_le_mul_left (g^r) (Nat.pow_le_pow_right (by omega : 0<b) ne.le)).trans lv
    omega
  have fine : n-W^r*A < G^r*b^(j-u) := by
    have v : g^r*b^j ≤ G^r*b^(j-u) := by
      calc
        _ = g^r*b^u*b^(j-u) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le uj]
        _ ≤ _ := Nat.mul_le_mul_right _ lv
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hn1.trans_le v)
  have x := d.supply _ _ hd (by omega) fine
  have y := h.channel hle (ha.trans lu) r
  have z := y.add x
  rw [Nat.add_sub_of_le (show W^r*A≤n by omega)] at z
  exact z.mono (by rw [Nat.succ_mul]; omega)

theorem Carrier.chain {r b k L t G : ℕ} (d : Carrier r b k L t G)
    (hb : 1<b) (hl : 0<L) (l : List ℕ)
    (hp : ∀ W ∈ l, Packet b k W ∧ W∣L) :
    Carrier r b k L (t+l.length) (l.foldl Nat.gcd G) := by
  induction l generalizing t G with
  | nil => simpa using d
  | cons W l ih =>
    obtain ⟨p,w⟩ := hp W (by simp)
    have step := d.merge p w hb hl
    rw [List.foldl_cons,List.length_cons,show t+(l.length+1)=t+1+l.length by omega]
    exact ih step (fun V h => hp V (List.mem_cons_of_mem _ h))

theorem assemble {r b k L W n n₀ j C : ℕ} (hb : 1<b) (hl : 0<L)
    (p : Packet b k W) (hw : W∣L) (l : List ℕ)
    (hp : ∀ V ∈ l, Packet b k V ∧ V∣L)
    (hc : Paid r n₀ C)
    (hmod : (l.foldl Nat.gcd W)^r ∣ n-n₀)
    (hlo : n₀+(1+l.length)*L^r ≤ n) (hhi : n < b^j)
    (budget : C+j+(1+l.length)*(k+1) ≤ r+1) : SumOfRPowerful r n := by
  have d := (Carrier.first (r:=r) p hw).chain hb hl l hp
  have u : n-n₀ < (l.foldl Nat.gcd W)^r*b^j :=
    lt_of_le_of_lt (Nat.sub_le _ _) (hhi.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos d.pos)))
  have v := hc.add (d.supply _ _ hmod (by omega) u)
  rw [Nat.add_sub_of_le (show n₀≤n by omega)] at v
  exact v.goal (by omega)

#print axioms Carrier.merge
#print axioms Carrier.chain
#print axioms assemble
end Erdos1107.Window
