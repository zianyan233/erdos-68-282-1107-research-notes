import LucasCheck
import MovingCone
import Finite
/-! 由 moving-tangent-audit.py 生成。 -/
namespace Erdos1107.Moving.Args
open LucasCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem pr2 : Nat.Prime 2 := by decide
theorem pr3 : Nat.Prime 3 := by decide
theorem pr5 : Nat.Prime 5 := by decide
theorem pr7 : Nat.Prime 7 := by decide
theorem pr11 : Nat.Prime 11 := by decide
theorem pr13 : Nat.Prime 13 := by decide
theorem pr17 : Nat.Prime 17 := by decide
theorem pr19 : Nat.Prime 19 := by decide
theorem pr23 : Nat.Prime 23 := by decide
theorem pr29 : Nat.Prime 29 := by decide
theorem pr31 : Nat.Prime 31 := by decide
theorem pr37 : Nat.Prime 37 := by decide
theorem pr41 : Nat.Prime 41 := by decide
theorem pr43 : Nat.Prime 43 := by decide
theorem pr47 : Nat.Prime 47 := by decide
theorem pr53 : Nat.Prime 53 :=
  prime 53 2 6 [2, 2, 13] ⟨pr2,pr2,pr13,trivial⟩ (by decide +kernel)
theorem pr73 : Nat.Prime 73 :=
  prime 73 5 7 [2, 2, 2, 3, 3] ⟨pr2,pr2,pr2,pr3,pr3,trivial⟩ (by decide +kernel)
theorem pr83 : Nat.Prime 83 :=
  prime 83 2 7 [2, 41] ⟨pr2,pr41,trivial⟩ (by decide +kernel)
theorem pr89 : Nat.Prime 89 :=
  prime 89 3 7 [2, 2, 2, 11] ⟨pr2,pr2,pr2,pr11,trivial⟩ (by decide +kernel)
theorem pr103 : Nat.Prime 103 :=
  prime 103 5 7 [2, 3, 17] ⟨pr2,pr3,pr17,trivial⟩ (by decide +kernel)
theorem pr107 : Nat.Prime 107 :=
  prime 107 2 7 [2, 53] ⟨pr2,pr53,trivial⟩ (by decide +kernel)
theorem pr109 : Nat.Prime 109 :=
  prime 109 6 7 [2, 2, 3, 3, 3] ⟨pr2,pr2,pr3,pr3,pr3,trivial⟩ (by decide +kernel)
theorem pr131 : Nat.Prime 131 :=
  prime 131 2 8 [2, 5, 13] ⟨pr2,pr5,pr13,trivial⟩ (by decide +kernel)
theorem pr137 : Nat.Prime 137 :=
  prime 137 3 8 [2, 2, 2, 17] ⟨pr2,pr2,pr2,pr17,trivial⟩ (by decide +kernel)
theorem pr139 : Nat.Prime 139 :=
  prime 139 2 8 [2, 3, 23] ⟨pr2,pr3,pr23,trivial⟩ (by decide +kernel)
theorem pr239 : Nat.Prime 239 :=
  prime 239 7 8 [2, 7, 17] ⟨pr2,pr7,pr17,trivial⟩ (by decide +kernel)
theorem pr263 : Nat.Prime 263 :=
  prime 263 5 9 [2, 131] ⟨pr2,pr131,trivial⟩ (by decide +kernel)
theorem pr293 : Nat.Prime 293 :=
  prime 293 2 9 [2, 2, 73] ⟨pr2,pr2,pr73,trivial⟩ (by decide +kernel)
theorem pr401 : Nat.Prime 401 :=
  prime 401 3 9 [2, 2, 2, 2, 5, 5] ⟨pr2,pr2,pr2,pr2,pr5,pr5,trivial⟩ (by decide +kernel)
theorem pr409 : Nat.Prime 409 :=
  prime 409 21 9 [2, 2, 2, 3, 17] ⟨pr2,pr2,pr2,pr3,pr17,trivial⟩ (by decide +kernel)
theorem pr439 : Nat.Prime 439 :=
  prime 439 15 9 [2, 3, 73] ⟨pr2,pr3,pr73,trivial⟩ (by decide +kernel)
theorem pr443 : Nat.Prime 443 :=
  prime 443 2 9 [2, 13, 17] ⟨pr2,pr13,pr17,trivial⟩ (by decide +kernel)
theorem pr479 : Nat.Prime 479 :=
  prime 479 13 9 [2, 239] ⟨pr2,pr239,trivial⟩ (by decide +kernel)
theorem pr557 : Nat.Prime 557 :=
  prime 557 2 10 [2, 2, 139] ⟨pr2,pr2,pr139,trivial⟩ (by decide +kernel)
theorem pr587 : Nat.Prime 587 :=
  prime 587 2 10 [2, 293] ⟨pr2,pr293,trivial⟩ (by decide +kernel)
theorem pr887 : Nat.Prime 887 :=
  prime 887 5 10 [2, 443] ⟨pr2,pr443,trivial⟩ (by decide +kernel)
theorem pr991 : Nat.Prime 991 :=
  prime 991 6 10 [2, 3, 3, 5, 11] ⟨pr2,pr3,pr3,pr5,pr11,trivial⟩ (by decide +kernel)
theorem pr1091 : Nat.Prime 1091 :=
  prime 1091 2 11 [2, 5, 109] ⟨pr2,pr5,pr109,trivial⟩ (by decide +kernel)
theorem pr1291 : Nat.Prime 1291 :=
  prime 1291 2 11 [2, 3, 5, 43] ⟨pr2,pr3,pr5,pr43,trivial⟩ (by decide +kernel)
theorem pr1613 : Nat.Prime 1613 :=
  prime 1613 3 11 [2, 2, 13, 31] ⟨pr2,pr2,pr13,pr31,trivial⟩ (by decide +kernel)
theorem pr1669 : Nat.Prime 1669 :=
  prime 1669 2 11 [2, 2, 3, 139] ⟨pr2,pr2,pr3,pr139,trivial⟩ (by decide +kernel)
theorem pr2251 : Nat.Prime 2251 :=
  prime 2251 7 12 [2, 3, 3, 5, 5, 5] ⟨pr2,pr3,pr3,pr5,pr5,pr5,trivial⟩ (by decide +kernel)
theorem pr2437 : Nat.Prime 2437 :=
  prime 2437 2 12 [2, 2, 3, 7, 29] ⟨pr2,pr2,pr3,pr7,pr29,trivial⟩ (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 :=
  prime 2621 2 12 [2, 2, 5, 131] ⟨pr2,pr2,pr5,pr131,trivial⟩ (by decide +kernel)
theorem pr2861 : Nat.Prime 2861 :=
  prime 2861 2 12 [2, 2, 5, 11, 13] ⟨pr2,pr2,pr5,pr11,pr13,trivial⟩ (by decide +kernel)
theorem pr3709 : Nat.Prime 3709 :=
  prime 3709 2 12 [2, 2, 3, 3, 103] ⟨pr2,pr2,pr3,pr3,pr103,trivial⟩ (by decide +kernel)
theorem pr3833 : Nat.Prime 3833 :=
  prime 3833 3 12 [2, 2, 2, 479] ⟨pr2,pr2,pr2,pr479,trivial⟩ (by decide +kernel)
theorem pr3889 : Nat.Prime 3889 :=
  prime 3889 11 12 [2, 2, 2, 2, 3, 3, 3, 3, 3] ⟨pr2,pr2,pr2,pr2,pr3,pr3,pr3,pr3,pr3,trivial⟩ (by decide +kernel)
theorem pr9241 : Nat.Prime 9241 :=
  prime 9241 13 14 [2, 2, 2, 3, 5, 7, 11] ⟨pr2,pr2,pr2,pr3,pr5,pr7,pr11,trivial⟩ (by decide +kernel)
theorem pr10427 : Nat.Prime 10427 :=
  prime 10427 2 14 [2, 13, 401] ⟨pr2,pr13,pr401,trivial⟩ (by decide +kernel)
theorem pr12377 : Nat.Prime 12377 :=
  prime 12377 6 14 [2, 2, 2, 7, 13, 17] ⟨pr2,pr2,pr2,pr7,pr13,pr17,trivial⟩ (by decide +kernel)
theorem pr16691 : Nat.Prime 16691 :=
  prime 16691 6 15 [2, 5, 1669] ⟨pr2,pr5,pr1669,trivial⟩ (by decide +kernel)
theorem pr29527 : Nat.Prime 29527 :=
  prime 29527 3 15 [2, 3, 7, 19, 37] ⟨pr2,pr3,pr7,pr19,pr37,trivial⟩ (by decide +kernel)
theorem pr36191 : Nat.Prime 36191 :=
  prime 36191 7 16 [2, 5, 7, 11, 47] ⟨pr2,pr5,pr7,pr11,pr47,trivial⟩ (by decide +kernel)
theorem pr45553 : Nat.Prime 45553 :=
  prime 45553 5 16 [2, 2, 2, 2, 3, 13, 73] ⟨pr2,pr2,pr2,pr2,pr3,pr13,pr73,trivial⟩ (by decide +kernel)
theorem pr434293 : Nat.Prime 434293 :=
  prime 434293 2 19 [2, 2, 3, 36191] ⟨pr2,pr2,pr3,pr36191,trivial⟩ (by decide +kernel)
theorem pr924101 : Nat.Prime 924101 :=
  prime 924101 2 20 [2, 2, 5, 5, 9241] ⟨pr2,pr2,pr5,pr5,pr9241,trivial⟩ (by decide +kernel)
theorem pr1712567 : Nat.Prime 1712567 :=
  prime 1712567 5 21 [2, 29, 29527] ⟨pr2,pr29,pr29527,trivial⟩ (by decide +kernel)
theorem pr5544607 : Nat.Prime 5544607 :=
  prime 5544607 3 23 [2, 3, 924101] ⟨pr2,pr3,pr924101,trivial⟩ (by decide +kernel)
theorem pr699680689 : Nat.Prime 699680689 :=
  prime 699680689 26 30 [2, 2, 2, 2, 3, 7, 1291, 1613] ⟨pr2,pr2,pr2,pr2,pr3,pr7,pr1291,pr1613,trivial⟩ (by decide +kernel)
theorem pr949962263 : Nat.Prime 949962263 :=
  prime 949962263 5 30 [2, 10427, 45553] ⟨pr2,pr10427,pr45553,trivial⟩ (by decide +kernel)
theorem pr1899924527 : Nat.Prime 1899924527 :=
  prime 1899924527 5 31 [2, 949962263] ⟨pr2,pr949962263,trivial⟩ (by decide +kernel)
theorem pr3805481929 : Nat.Prime 3805481929 :=
  prime 3805481929 13 32 [2, 2, 2, 3, 23, 557, 12377] ⟨pr2,pr2,pr2,pr3,pr23,pr557,pr12377,trivial⟩ (by decide +kernel)
theorem pr5522428573 : Nat.Prime 5522428573 :=
  prime 5522428573 6 33 [2, 2, 3, 83, 5544607] ⟨pr2,pr2,pr3,pr83,pr5544607,trivial⟩ (by decide +kernel)
theorem pr6755861909 : Nat.Prime 6755861909 :=
  prime 6755861909 2 33 [2, 2, 3889, 434293] ⟨pr2,pr2,pr3889,pr434293,trivial⟩ (by decide +kernel)
theorem pr23601904483 : Nat.Prime 23601904483 :=
  prime 23601904483 2 35 [2, 3, 13, 89, 887, 3833] ⟨pr2,pr3,pr13,pr89,pr887,pr3833,trivial⟩ (by decide +kernel)
theorem pr26551638769 : Nat.Prime 26551638769 :=
  prime 26551638769 11 35 [2, 2, 2, 2, 3, 17, 19, 1712567] ⟨pr2,pr2,pr2,pr2,pr3,pr17,pr19,pr1712567,trivial⟩ (by decide +kernel)
theorem pr905704699103 : Nat.Prime 905704699103 :=
  prime 905704699103 5 40 [2, 7, 17, 3805481929] ⟨pr2,pr7,pr17,pr3805481929,trivial⟩ (by decide +kernel)
theorem pr1702332376193 : Nat.Prime 1702332376193 :=
  prime 1702332376193 3 41 [2, 2, 2, 2, 2, 2, 2, 7, 1899924527] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr7,pr1899924527,trivial⟩ (by decide +kernel)
theorem pr5050807559363 : Nat.Prime 5050807559363 :=
  prime 5050807559363 2 43 [2, 107, 23601904483] ⟨pr2,pr107,pr23601904483,trivial⟩ (by decide +kernel)
theorem pr5325185762296321 : Nat.Prime 5325185762296321 :=
  prime 5325185762296321 7 53 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 991, 699680689] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr3,pr5,pr991,pr699680689,trivial⟩ (by decide +kernel)
theorem pr30971059890114517 : Nat.Prime 30971059890114517 :=
  prime 30971059890114517 11 55 [2, 2, 3, 103, 3709, 6755861909] ⟨pr2,pr2,pr3,pr103,pr3709,pr6755861909,trivial⟩ (by decide +kernel)
theorem pr63902229147555853 : Nat.Prime 63902229147555853 :=
  prime 63902229147555853 7 56 [2, 2, 3, 5325185762296321] ⟨pr2,pr2,pr3,pr5325185762296321,trivial⟩ (by decide +kernel)
theorem pr498478554531214633 : Nat.Prime 498478554531214633 :=
  prime 498478554531214633 5 59 [2, 2, 2, 3, 3, 239, 1091, 26551638769] ⟨pr2,pr2,pr2,pr3,pr3,pr239,pr1091,pr26551638769,trivial⟩ (by decide +kernel)
theorem pr3547242758631347257 : Nat.Prime 3547242758631347257 :=
  prime 3547242758631347257 7 62 [2, 2, 2, 3, 13, 2251, 5050807559363] ⟨pr2,pr2,pr2,pr3,pr13,pr2251,pr5050807559363,trivial⟩ (by decide +kernel)
theorem pr4168484140708779029 : Nat.Prime 4168484140708779029 :=
  prime 4168484140708779029 2 62 [2, 2, 439, 2621, 905704699103] ⟨pr2,pr2,pr439,pr2621,pr905704699103,trivial⟩ (by decide +kernel)
theorem pr237181200986971915309615267 : Nat.Prime 237181200986971915309615267 :=
  prime 237181200986971915309615267 7 88 [2, 3, 3, 7, 7, 41, 43, 43, 3547242758631347257] ⟨pr2,pr3,pr3,pr7,pr7,pr41,pr43,pr43,pr3547242758631347257,trivial⟩ (by decide +kernel)
theorem pr51544540284355933727893132657 : Nat.Prime 51544540284355933727893132657 :=
  prime 51544540284355933727893132657 15 96 [2, 2, 2, 2, 3, 7, 263, 409, 2861, 498478554531214633] ⟨pr2,pr2,pr2,pr2,pr3,pr7,pr263,pr409,pr2861,pr498478554531214633,trivial⟩ (by decide +kernel)
theorem pr259950596281721219179338332633 : Nat.Prime 259950596281721219179338332633 :=
  prime 259950596281721219179338332633 3 98 [2, 2, 2, 137, 237181200986971915309615267] ⟨pr2,pr2,pr2,pr137,pr237181200986971915309615267,trivial⟩ (by decide +kernel)
theorem pr198842092041180644395472029301842211 : Nat.Prime 198842092041180644395472029301842211 :=
  prime 198842092041180644395472029301842211 6 118 [2, 5, 29, 83, 83, 587, 2437, 16691, 4168484140708779029] ⟨pr2,pr5,pr29,pr83,pr83,pr587,pr2437,pr16691,pr4168484140708779029,trivial⟩ (by decide +kernel)

def caseOK (m C H U K p x y z t old : ℕ) : Prop :=
  m<p ∧ 0<K ∧ 0<C ∧ 0<x ∧ 0<y ∧ 0<z ∧ 0<t ∧
  H^3 + m*K^3=C*U^3 ∧ H^3<m*K^3 ∧ H≠K ∧
  H^2*(x+y+z) + C^2*U^2*t = m*K^2*p ∧
  x+y+z+old*t≠m*p ∧ x^3+y^3+z^3+C^4*t^3=m*p^3

theorem take {m C H U K p x y z t old : ℕ} (h : caseOK m C H U K p x y z t old) :
    SumOfRPowerful 3 (m*p^3) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := h
  exact Cone.original (Nat.full_of_le_full 3 _ (by decide : 3≤4) (full_pow C 4)) e
theorem data7 : Nat.Prime 198842092041180644395472029301842211 ∧ caseOK 7 1 65882 90271 40049 198842092041180644395472029301842211 32062750230955199640283599588398838 28852430004033357285952238835096922 380102493151918277700327992857156972 39058398508151326091159086814381349 4 :=
  ⟨pr198842092041180644395472029301842211,by unfold caseOK; decide +kernel⟩
#print axioms data7
theorem original7 : SumOfRPowerful 3 (7*198842092041180644395472029301842211^3) := take data7.2
#print axioms original7
theorem data23 : Nat.Prime 1702332376193 ∧ caseOK 23 22 15 8 7 1702332376193 752009704485 753344604615 4815227364315 16025236036 484 :=
  ⟨pr1702332376193,by unfold caseOK; decide +kernel⟩
#print axioms data23
theorem original23 : SumOfRPowerful 3 (23*1702332376193^3) := take data23.2
#print axioms original23
theorem data53 : Nat.Prime 5522428573 ∧ caseOK 53 52 35 18 17 5522428573 14207847580 14049954905 14280373220 37071021 2704 :=
  ⟨pr5522428573,by unfold caseOK; decide +kernel⟩
#print axioms data53
theorem original53 : SumOfRPowerful 3 (53*5522428573^3) := take data53.2
#print axioms original53
theorem data77 : Nat.Prime 63902229147555853 ∧ caseOK 77 76 51 26 25 63902229147555853 181112646770799645 177985180498113051 180664926915727353 428054634892976 5776 :=
  ⟨pr63902229147555853,by unfold caseOK; decide +kernel⟩
#print axioms data77
theorem original77 : SumOfRPowerful 3 (77*63902229147555853^3) := take data77.2
#print axioms original77
theorem data95 : Nat.Prime 30971059890114517 ∧ caseOK 95 94 63 32 31 30971059890114517 90603002284844805 91440846289403595 91068187874056443 192695502596432 8836 :=
  ⟨pr30971059890114517,by unfold caseOK; decide +kernel⟩
#print axioms data95
theorem original95 : SumOfRPowerful 3 (95*30971059890114517^3) := take data95.2
#print axioms original95
theorem data1967 : Nat.Prime 51544540284355933727893132657 ∧ caseOK 1967 1966 1311 656 655 51544540284355933727893132657 186764254166371966255798424529 186677567843379569330963418399 186782681016040944287928429615 25572513227654940320183792 3865156 :=
  ⟨pr51544540284355933727893132657,by unfold caseOK; decide +kernel⟩
#print axioms data1967
theorem original1967 : SumOfRPowerful 3 (1967*51544540284355933727893132657^3) := take data1967.2
#print axioms original1967
theorem data2039 : Nat.Prime 259950596281721219179338332633 ∧ caseOK 2039 2038 1359 680 679 259950596281721219179338332633 947946246199514858982010385763 943357956245297593005409344207 935130954180059758577235707037 124521325538548236440392780 4153444 :=
  ⟨pr259950596281721219179338332633,by unfold caseOK; decide +kernel⟩
#print axioms data2039
theorem original2039 : SumOfRPowerful 3 (2039*259950596281721219179338332633^3) := take data2039.2
#print axioms original2039

theorem seven : ∀ m ∈ [7,23,53,77,95,1967,2039], ¬ SumOfRPowerful 3 m ∧ ∃ p : ℕ, Nat.Prime p ∧ m < p ∧
    SumOfRPowerful 3 (m*p^3) := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 198842092041180644395472029301842211, data7.1, by decide, original7⟩
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 1702332376193, data23.1, by decide, original23⟩
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 5522428573, data53.1, by decide, original53⟩
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 63902229147555853, data77.1, by decide, original77⟩
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 30971059890114517, data95.1, by decide, original95⟩
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 51544540284355933727893132657, data1967.1, by decide, original1967⟩
  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, 259950596281721219179338332633, data2039.1, by decide, original2039⟩
#print axioms seven
end Erdos1107.Moving.Args
