import BridgeLayers
namespace E68.Bridge
open E68.Quad E68.Differences E68.Transfer
noncomputable section
set_option maxHeartbeats 1500000

def b (n h : ℕ) := n+h+h
def num (n h : ℕ) := (b n h+1) * (b n h).choose h * (b n h).choose n
def den (n h : ℕ) := n.descFactorial (n-(h+h))
def tau (n h : ℕ) : ℝ := ((b n h+1).factorial:ℝ)/(n+h).factorial
def K (n h l : ℕ) : ℝ :=
  ((n+h).factorial:ℝ)*Transfer.P (n+h) l/(b n h).factorial
def phi (n h l : ℕ) : ℝ :=
  tau n h * Δ l (r 1) (n+h) / h.factorial

theorem den_eq {n h : ℕ} (hh : h+h ≤ n) :
    (h+h).factorial * den n h = n.factorial := by
  have he := Nat.factorial_mul_descFactorial (Nat.sub_le n (h+h))
  rw [Nat.sub_sub_self hh] at he
  exact he

theorem den_short {n h : ℕ} (hh : h+h ≤ n) (hm : n ≤ h+h+1) :
    den n h = 1 ∨ den n h = n := by
  by_cases he : n=h+h
  · left; simp [den,he]
  · right; simp [den,show n-(h+h)=1 by omega,Nat.descFactorial]

theorem num_bound (n h : ℕ) : num n h ≤ (b n h+1)*4^(b n h) := by
  unfold num
  rw [mul_assoc,show (4:ℕ)=2*2 by rfl,mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))

theorem balance {n h : ℕ} (hh : h+h ≤ n) :
    num n h * (n.factorial^2 * h.factorial * (n+h).factorial) =
      den n h * (b n h).factorial * (b n h+1).factorial := by
  have he : (b n h).choose n * (h+h).factorial * n.factorial = (b n h).factorial := by
    rw [show b n h = h+h+n by unfold b; omega,Nat.add_choose_mul_factorial_mul_factorial]
  have hf : (b n h).choose h * (n+h).factorial * h.factorial = (b n h).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial _ _
  rw [Nat.factorial_succ]
  calc
    _ = (b n h+1)*((b n h).choose h * (n+h).factorial * h.factorial)*
       ((b n h).choose n * n.factorial)*n.factorial := by unfold num; ring
    _ = (b n h+1)*(b n h).factorial*
       ((b n h).choose n * (h+h).factorial * n.factorial)*den n h := by
        rw [hf,← den_eq hh]; ring
    _ = _ := by rw [he];ring

theorem U_link {n h : ℕ} (hh : h+h ≤ n) (l : ℕ) :
    den n h * tau n h * u n h l = num n h * K n h l * n.factorial := by
  have hu : (↑((n+h).choose n):ℝ)*h.factorial*n.factorial = (n+h).factorial := by
    exact_mod_cast Ufac n h
  have hc : (num n h:ℝ) * ((n.factorial:ℝ)^2 * h.factorial * (n+h).factorial) =
      den n h * ((b n h).factorial:ℝ) * (b n h+1).factorial := by exact_mod_cast balance hh
  rw [tau,K,u,Nat.cast_mul]
  field_simp
  linear_combination (Transfer.P (n+h) l:ℝ) *
     (((n+h).choose n:ℝ) * (-hc) + (num n h:ℝ)*n.factorial*(n+h).factorial*hu)

theorem jet {n h l : ℕ} (hh : h+h ≤ n) (hl : h ≤ l) :
    den n h * tau n h * (u n h l * c n - v n h l) =
    den n h * (-1:ℝ)^l * phi n h l - num n h * K n h l * (n.factorial*(r 1 n-c n)) := by
  have hx : tau n h * (u n h l * r 1 n - v n h l) = (-1:ℝ)^l * phi n h l := by
    rw [phi]
    field_simp
    linear_combination tau n h * E68.Transfer.shifted hl n
  rw [←mul_assoc ((↑(num n h):ℝ)*K n h l) (n.factorial:ℝ),← U_link hh]
  linear_combination (den n h:ℝ)*hx

end
#print axioms den_short
#print axioms num_bound
#print axioms balance
#print axioms U_link
#print axioms jet
end E68.Bridge
