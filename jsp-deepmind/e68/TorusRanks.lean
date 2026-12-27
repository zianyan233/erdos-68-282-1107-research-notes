import TorusImage
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail Polynomial Finset
set_option maxHeartbeats 2000000

theorem slow {m : ℕ} {d : ℕ → ℕ} {a b : ℕ}
    (h₀ : 1 ≤ d 0) (_ha : 0<a) (ht : b^m*d m < a^m) :
    ∃ k<m, b*d (k+1) ≤ a*d k := by
  by_contra! he
  have h : ∀ k≤m, a^k ≤ b^k*d k := by
    intro k hk
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ,pow_succ,mul_assoc]
      calc
        _ ≤ b^k*d k*a := Nat.mul_le_mul_right a (ih (by omega))
        _ = b^k*(a*d k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (he k hk).le
  exact ht.not_ge (h m le_rfl)

theorem ranks {r l a b M m : ℕ} {d R s : ℕ → ℕ}
    (h₀ : 1 ≤ d 0) (ha : 0<a) (hb : 0<b)
    (ht : b^m*d m < a^m)
    (hr : ∀ k<m, 0<R k ∧ R k ≤ M)
    (hs : ∀ k<m, d k ≤ s k ∧ R k ≤ d (k+1)+s k)
    (hq : ∀ k<m, s k*l ≤ R k*(r+R k)) :
    b*l ≤ (a+b)*(r+M) := by
  obtain ⟨k,hk,h⟩ := slow h₀ ha ht
  obtain ⟨hR,hM⟩ := hr k hk
  obtain ⟨h₁,h₂⟩ := hs k hk
  have hc : b*R k ≤ (a+b)*s k := by
    rw [add_mul]
    have hx := Nat.mul_le_mul_left b h₂
    rw [mul_add] at hx
    exact hx.trans (Nat.add_le_add_right (h.trans (Nat.mul_le_mul_left _ h₁)) _)
  have hp : 0<s k := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hc
    exact (Nat.mul_pos hb hR).not_ge hc
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = b*(s k*l) := by ring
    _ ≤ b*(R k*(r+R k)) := Nat.mul_le_mul_left _ (hq k hk)
    _ = b*R k*(r+R k) := by ring
    _ ≤ (a+b)*s k*(r+M) := Nat.mul_le_mul hc (Nat.add_le_add_left hM _)
    _ = _ := by ring

theorem short_image {r l M m : ℕ} {d R s : ℕ → ℕ}
    (h₀ : 1 ≤ d 0) (ht : 50^m*d m < 51^m)
    (hr : ∀ k<m, 0<R k ∧ R k ≤ M)
    (hs : ∀ k<m, d k ≤ s k ∧ R k ≤ d (k+1)+s k)
    (hq : ∀ k<m, s k*l ≤ R k*(r+R k)) :
    50*l ≤ 101*(r+M) :=
  ranks h₀ (by decide : 0<51) (by decide : 0<50) ht hr hs hq

theorem robust_step {n r l R s a₀ a₁ H M A B : ℕ}
    (hn : 0<n) (hR : 0<R) (hM : R ≤ M) (_hab : B<A)
    (h₀ : n*a₀ ≤ n*s + H) (h₁ : R ≤ s+a₁)
    (hd : A*(n*a₁+H) ≤ A*(n*a₀) + B*(n*R))
    (hq : s*l ≤ R*(r+R)) :
    (A-B)*l ≤ (2*A)*(r+M) := by
  have hs : (A-B)*R ≤ 2*A*s := by
    apply Nat.le_of_mul_le_mul_left _ hn
    have hh : A* (n*R) ≤ A*(n*s) + A*(n*a₁) := by
      rw [←mul_add,←mul_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
    have hh' := Nat.mul_le_mul_left A h₀
    have he : A*(n*R) ≤ 2*A*(n*s) + B*(n*R) := by
      rw [mul_add] at hd hh'
      rw [mul_assoc 2]
      omega
    have he' := Nat.sub_le_iff_le_add.mpr he
    rw [←Nat.sub_mul] at he'
    convert he' using 1 <;> ring
  apply Nat.le_of_mul_le_mul_left _ hR
  calc
    _ = (A-B)*R*l := by ring
    _ ≤ 2*A*s*l := Nat.mul_le_mul_right _ hs
    _ = 2*A*(s*l) := by ring
    _ ≤ 2*A*(R*(r+R)) := Nat.mul_le_mul_left _ hq
    _ ≤ 2*A*(R*(r+M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end E68.Torus
#print axioms E68.Torus.slow
#print axioms E68.Torus.ranks
#print axioms E68.Torus.short_image
#print axioms E68.Torus.robust_step
