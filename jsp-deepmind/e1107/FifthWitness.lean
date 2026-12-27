import FlexArc
/-! AO：验证预设商超过逐点窗时的两条独立命中。 -/
namespace Erdos1107.Flex.Example
open Nat

def H : ℕ := 720*2^231
def m : ℕ := 72927133048281451419182449613056518692566777232805671674608666611052143030647969130155133546195661400152128781752718750001
def T₁ : ℕ := 39572696887401762101762500728642626250001
def T₂ : ℕ := 32736976055512596187898441950192128750001
def V₁ : ℕ := 2101204575260353365726153059203744265756651908037799985023450104510236583476144
def V₂ : ℕ := 2615104140052150701045837167049462649357211110889678005969680437111736643584778

def tail (h t : ℕ) := h^5*t^3
def HasTail (n a : ℕ) : Prop :=
  ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 0<a ∧ Full 3 x ∧ Full 3 y ∧ Full 3 z ∧ Full 3 a ∧
      x+y+z+a=n

def X (k v : ℕ) := 4*v^2+2*k*v-k^2
def Y (k v : ℕ) := 9*k^2+6*k*v-4*v^2
def Z (k v : ℕ) := 4*k^2-4*k*v-4*v^2
def W : ℕ := 15^6

theorem witness (h n k v t : ℕ) (hx : 0<X k v) (hy : 0<Y k v) (hz : 0<Z k v)
    (ha : 0<tail h t) (he : 2 ∣ Z k v)
    (eq : W*5*(X k v)^3+W*(Y k v)^3+W*4*(Z k v)^3+tail h t=n) :
    HasTail n (tail h t) := by
  have hw : Full 3 W := full_of_le_full 3 _ (by decide : 3≤6) (full_pow 15 6)
  have fw : 0<W := by decide
  refine ⟨_,_,_,?_,?_,?_,ha,?_,?_,?_,?_,eq⟩
  · positivity
  · positivity
  · positivity
  · exact multiply hw (fun p _ hp => Or.inl (hp.trans (by decide : 5∣W)))
  · exact full_mul hw (full_pow _ 3)
  · apply multiply hw
    intro p hp h4
    have h2 := hp.dvd_of_dvd_pow (show p∣2^2 from h4)
    exact Or.inr (h2.trans he)
  · exact full_mul (full_of_le_full 3 _ (by decide : 3≤5) (full_pow h 5)) (full_pow t 3)

theorem both : H^5<m^3 ∧ m<H^2 ∧ tail H T₁ ≠ tail H T₂ ∧
    HasTail (H^5*m) (tail H T₁) ∧ HasTail (H^5*m) (tail H T₂) := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · apply witness H _ (H*2614193) V₁ <;> decide
  · apply witness H _ (H*3212777) V₂ <;> decide

theorem original_count : SumOfRPowerful 3 (H^5*m) := by
  obtain ⟨x,y,z,h⟩ := both.2.2.2.1
  exact positive_goal ⟨x,y,z,_,h⟩

#print axioms witness
#print axioms both
#print axioms original_count
end Erdos1107.Flex.Example
