import RootActual
namespace E68.Lane
noncomputable section
set_option maxHeartbeats 1450000

theorem lock {Q R r T x : ℝ} (hr : Q*r=R) (hx : x*(1+T^2*(Q-R))=r) :
    (R*T)^2*(1-x) = R*(1+Q*T^2)*(r-x) := by
  subst R
  linarith only [congrArg (fun v => Q*r*v) hx]

theorem AG3 {Q r A M x u d : ℝ} (hu : u=r-x) (hd : d=x*(1-r))
    (ha : A*r=Q*r^2+M^2) (hm : M^2*(1-x)=A*u) (z : ℝ) :
    Q*(z*(u+d*z))^2 - A*z*(u+d*z)*(1-x*z) + M^2*(1-x)*z*(1-x*z) =
     z^2*(z-1)*((2*Q*u*d + A*d*x + Q*d^2) + Q*d^2*z) := by
  have hp : A*d*(1-x) = Q*(u+d)^2 := by
    have hw : d = r*(1-x)-u := by rw [hu,hd];ring
    rw [hw,add_sub_cancel]
    linarith only [congrArg (fun v => v*(1-x)^2) ha,congrArg (fun v => v*(1-x)) hm]
  linarith only [congrArg (fun v => z^2*v) hp,congrArg (fun v => v*z*(1-x*z)) hm]

theorem AG3_choice {Q R r : ℝ} (h : Q*r=R) (T : ℝ) :
    R*(1+Q*T^2)*r=Q*r^2+(R*T)^2 := by
  subst R;ring

#print axioms lock
#print axioms AG3
#print axioms AG3_choice
end
end E68.Lane
