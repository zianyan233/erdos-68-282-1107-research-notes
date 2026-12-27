import FlatBase
/-! 由 flat-tables.py 生成；Lean 只核整数多项式恒等式、符号及满性。 -/
namespace Erdos1107.Flex.Flat
open Nat
set_option maxHeartbeats 2000000

theorem cheap : Strip 313 1700 3600 := by
  intro H T hH hl hr he
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp he.symm
  push_cast at hv
  let t := (1700:ℤ)*H+3600*v
  have ht : (T:ℤ)=t := by unfold t;omega
  have hl' : 0≤t-313*(H:ℤ) := by omega
  have hr' : 0≤314*(H:ℤ)-t := by omega
  have hp : 0<t-313*(H:ℤ)+(314*(H:ℤ)-t) := by omega
  let x := (1:ℤ)*(H:ℤ)^2+(10)*H*v+(20)*v^2
  have hx : 0<x := by
    apply posQuad hl' hr' hp (a:=1483920) (b:=2987280)
      (d:=1503380) (c:=12960000) (by decide) (by decide) (by decide) (by decide)
    unfold x t;ring
  let y := (11:ℤ)*(H:ℤ)^2+(-10)*H*v+(-100)*v^2
  have hy : 0<y := by
    apply posQuad hl' hr' hp (a:=356400) (b:=471600)
      (d:=115100) (c:=12960000) (by decide) (by decide) (by decide) (by decide)
    unfold y t;ring
  let z := (-2:ℤ)*(H:ℤ)^2+(-30)*H*v+(-50)*v^2
  have hz : 0<z := by
    apply posQuad hl' hr' hp (a:=27718200) (b:=55405800)
      (d:=27687550) (c:=12960000) (by decide) (by decide) (by decide) (by decide)
    unfold z t;ring
  refine cubeTriple (a:=625) (b:=1) (c:=32) (by decide) (by decide) (by decide)
    (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 5 4))
    (full_pow 1 3)
    (full_of_le_full 3 _ (by decide : 3≤5) (full_pow 2 5))
    hx hy hz ?_
  rw [ht]
  unfold t x y z;push_cast;ring

#print axioms cheap

theorem two : Strip 210345591743828864978 1390087679875874650678802 3964245792455552435037360 := by
  intro H T hH hl hr he
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp he.symm
  push_cast at hv
  let t := (1390087679875874650678802:ℤ)*H+3964245792455552435037360*v
  have ht : (T:ℤ)=t := by unfold t;omega
  have hl' : 0≤t-210345591743828864978*(H:ℤ) := by omega
  have hr' : 0≤210345591743828864979*(H:ℤ)-t := by omega
  have hp : 0<t-210345591743828864978*(H:ℤ)+(210345591743828864979*(H:ℤ)-t) := by omega
  let x := (700448051759:ℤ)*(H:ℤ)^2+(3995355137950)*H*v+(5697375607220)*v^2
  have hx : 0<x := by
    apply posQuad hl' hr' hp (a:=57727970066773856499328700193358039083978297725780) (b:=115455940133547711735305173155477628912953220843680)
      (d:=57727970066773855235976472962119589834672298725120) (c:=15715244703001550911471943506646708102944595769600) (by decide) (by decide) (by decide) (by decide)
    unfold x t;ring
  let y := (-1315360552:ℤ)*(H:ℤ)^2+(-7503619620)*H*v+(-10701306550)*v^2
  have hy : 0<y := by
    apply posQuad hl' hr' hp (a:=512715072038054791041630802022477727781538339309450) (b:=1025430144076109582082447268674269235981892706740800)
      (d:=512715072038054791040816466651791508200343666124800) (c:=15715244703001550911471943506646708102944595769600) (by decide) (by decide) (by decide) (by decide)
    unfold y t;ring
  let z := (-84622678201589:ℤ)*(H:ℤ)^2+(-482687609729950)*H*v+(-688312317818620)*v^2
  have hz : 0<z := by
    apply posQuad hl' hr' hp (a:=36820638871274267273823405289568488515499596450315620) (b:=73641277742548534700593863611185451348972998415994720)
      (d:=36820638871274267426770458321616962832785089647860480) (c:=15715244703001550911471943506646708102944595769600) (by decide) (by decide) (by decide) (by decide)
    unfold z t;ring
  refine cubeTriple (a:=25856961601) (b:=6057148396803856) (c:=14641) (by decide) (by decide) (by decide)
    (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 401 4))
    (full_mul (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 2 4)) (full_mul (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 11 4)) (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 401 4))))
    (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 11 4))
    hx hy hz ?_
  rw [ht]
  unfold t x y z;push_cast;ring

#print axioms two

theorem four : Strip 143143036 821362084 1996703280 := by
  intro H T hH hl hr he
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp he.symm
  push_cast at hv
  let t := (821362084:ℤ)*H+1996703280*v
  have ht : (T:ℤ)=t := by unfold t;omega
  have hl' : 0≤t-143143036*(H:ℤ) := by omega
  have hr' : 0≤143143037*(H:ℤ)-t := by omega
  have hp : 0<t-143143036*(H:ℤ)+(143143037*(H:ℤ)-t) := by omega
  let x := (1699:ℤ)*(H:ℤ)^2+(9110)*H*v+(12100)*v^2
  have hx : 0<x := by
    apply posQuad hl' hr' hp (a:=2602969505005252900) (b:=5205937232944562400)
      (d:=2602967727939321600) (c:=3986823988362758400) (by decide) (by decide) (by decide) (by decide)
    unfold x t;ring
  let y := (-122:ℤ)*(H:ℤ)^2+(-790)*H*v+(-1210)*v^2
  have hy : 0<y := by
    apply posQuad hl' hr' hp (a:=26850106411967328710) (b:=53700212760040154880)
      (d:=26850106348072824960) (c:=3986823988362758400) (by decide) (by decide) (by decide) (by decide)
    unfold y t;ring
  let z := (-41399:ℤ)*(H:ℤ)^2+(-221430)*H*v+(-292820)*v^2
  have hz : 0<z := by
    apply posQuad hl' hr' hp (a:=118807309915405887820) (b:=237614664768616380960)
      (d:=118807354853210200320) (c:=3986823988362758400) (by decide) (by decide) (by decide) (by decide)
    unfold z t;ring
  refine cubeTriple (a:=14641) (b:=468512) (c:=1) (by decide) (by decide) (by decide)
    (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 11 4))
    (full_mul (full_of_le_full 3 _ (by decide : 3≤5) (full_pow 2 5)) (full_of_le_full 3 _ (by decide : 3≤4) (full_pow 11 4)))
    (full_pow 1 3)
    hx hy hz ?_
  rw [ht]
  unfold t x y z;push_cast;ring

#print axioms four

end Erdos1107.Flex.Flat
