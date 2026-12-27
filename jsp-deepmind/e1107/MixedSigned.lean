import Mixed

/-! AJ：若立方体顶点的 H 值都在 W，边长乘积给出有界长度和差。 -/
namespace Erdos1107.Pivot
variable {R : Type*} [CommRing R]

def Box (f : R → R) (W : Set R) : List R → R → Prop
  | [],x => f x ∈ W
  | h::s,x => Box f W s x ∧ Box f W s (x+h)

def Balance (W : Set R) (m : ℕ) (z : R) : Prop :=
  ∃ a b : List R, a.length=m ∧ b.length=m ∧
   (∀ x∈a,x∈W) ∧ (∀ x∈b,x∈W) ∧ z=a.sum-b.sum

lemma balance_sub {W : Set R} {m : ℕ} {x y : R} (hx : Balance W m x) (hy : Balance W m y) :
    Balance W (2*m) (x-y) := by
  obtain ⟨a,b,ha,hb,ha',hb',rfl⟩ := hx
  obtain ⟨c,d,hc,hd,hc',hd',rfl⟩ := hy
  refine ⟨a++d,b++c,by simp [ha,hd,two_mul],by simp [hb,hc,two_mul],?_,?_,?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (ha' z) (hd' z)
  · intro z hz
    exact (List.mem_append.mp hz).elim (hb' z) (hc' z)
  · rw [List.sum_append,List.sum_append];ring

theorem mixed_balance {W : Set R} {s : List R} {f : R → R} {x : R}
    (hp : s≠[]) (hb : Box f W s x) : Balance W (2^(s.length-1)) (mixed s f x) := by
  induction s generalizing x with
  | nil => exact (hp rfl).elim
  | cons h s ih =>
    rw [mixed_expand]
    cases s with
    | nil =>
      have h0 : f x∈W ∧ f (x+h)∈W := hb
      exact ⟨[f (x+h)],[f x],by simp,by simp,by simpa using h0.2,
        by simpa using h0.1,by simp [mixed]⟩
    | cons a s =>
      rw [List.length_cons,List.length_cons,Nat.add_sub_cancel,pow_succ']
      exact balance_sub (ih (by simp) hb.2) (ih (by simp) hb.1)

theorem product_balance {W : Set R} {s : List R} {c : ℕ → R} {x : R}
    (hp : s≠[]) (hb : Box (fun y => ∑ i∈Finset.range (s.length+1), c i*y^i) W s x) :
    Balance W (2^(s.length-1)) (c s.length*(s.length.factorial:R)*s.prod) := by
  rw [← mixed_poly s c x]
  exact mixed_balance hp hb

#print axioms balance_sub
#print axioms mixed_balance
#print axioms product_balance

end Erdos1107.Pivot
