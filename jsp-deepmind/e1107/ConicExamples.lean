import LucasCheck
import ConicLift
import Finite
/-! BJ 整体证据见 conic-cert.json；由 conic-audit.py 再生成。 -/
namespace Erdos1107.Conic.Examples
open LucasCheck
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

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
theorem pr59 : Nat.Prime 59 :=
  prime 59 2 6 [2, 29] ⟨pr2,pr29,trivial⟩ (by decide +kernel)
theorem pr61 : Nat.Prime 61 :=
  prime 61 2 6 [2, 2, 3, 5] ⟨pr2,pr2,pr3,pr5,trivial⟩ (by decide +kernel)
theorem pr67 : Nat.Prime 67 :=
  prime 67 2 7 [2, 3, 11] ⟨pr2,pr3,pr11,trivial⟩ (by decide +kernel)
theorem pr71 : Nat.Prime 71 :=
  prime 71 7 7 [2, 5, 7] ⟨pr2,pr5,pr7,trivial⟩ (by decide +kernel)
theorem pr73 : Nat.Prime 73 :=
  prime 73 5 7 [2, 2, 2, 3, 3] ⟨pr2,pr2,pr2,pr3,pr3,trivial⟩ (by decide +kernel)
theorem pr79 : Nat.Prime 79 :=
  prime 79 3 7 [2, 3, 13] ⟨pr2,pr3,pr13,trivial⟩ (by decide +kernel)
theorem pr83 : Nat.Prime 83 :=
  prime 83 2 7 [2, 41] ⟨pr2,pr41,trivial⟩ (by decide +kernel)
theorem pr89 : Nat.Prime 89 :=
  prime 89 3 7 [2, 2, 2, 11] ⟨pr2,pr2,pr2,pr11,trivial⟩ (by decide +kernel)
theorem pr97 : Nat.Prime 97 :=
  prime 97 5 7 [2, 2, 2, 2, 2, 3] ⟨pr2,pr2,pr2,pr2,pr2,pr3,trivial⟩ (by decide +kernel)
theorem pr101 : Nat.Prime 101 :=
  prime 101 2 7 [2, 2, 5, 5] ⟨pr2,pr2,pr5,pr5,trivial⟩ (by decide +kernel)
theorem pr103 : Nat.Prime 103 :=
  prime 103 5 7 [2, 3, 17] ⟨pr2,pr3,pr17,trivial⟩ (by decide +kernel)
theorem pr107 : Nat.Prime 107 :=
  prime 107 2 7 [2, 53] ⟨pr2,pr53,trivial⟩ (by decide +kernel)
theorem pr109 : Nat.Prime 109 :=
  prime 109 6 7 [2, 2, 3, 3, 3] ⟨pr2,pr2,pr3,pr3,pr3,trivial⟩ (by decide +kernel)
theorem pr113 : Nat.Prime 113 :=
  prime 113 3 7 [2, 2, 2, 2, 7] ⟨pr2,pr2,pr2,pr2,pr7,trivial⟩ (by decide +kernel)
theorem pr131 : Nat.Prime 131 :=
  prime 131 2 8 [2, 5, 13] ⟨pr2,pr5,pr13,trivial⟩ (by decide +kernel)
theorem pr137 : Nat.Prime 137 :=
  prime 137 3 8 [2, 2, 2, 17] ⟨pr2,pr2,pr2,pr17,trivial⟩ (by decide +kernel)
theorem pr139 : Nat.Prime 139 :=
  prime 139 2 8 [2, 3, 23] ⟨pr2,pr3,pr23,trivial⟩ (by decide +kernel)
theorem pr149 : Nat.Prime 149 :=
  prime 149 2 8 [2, 2, 37] ⟨pr2,pr2,pr37,trivial⟩ (by decide +kernel)
theorem pr151 : Nat.Prime 151 :=
  prime 151 6 8 [2, 3, 5, 5] ⟨pr2,pr3,pr5,pr5,trivial⟩ (by decide +kernel)
theorem pr157 : Nat.Prime 157 :=
  prime 157 5 8 [2, 2, 3, 13] ⟨pr2,pr2,pr3,pr13,trivial⟩ (by decide +kernel)
theorem pr163 : Nat.Prime 163 :=
  prime 163 2 8 [2, 3, 3, 3, 3] ⟨pr2,pr3,pr3,pr3,pr3,trivial⟩ (by decide +kernel)
theorem pr167 : Nat.Prime 167 :=
  prime 167 5 8 [2, 83] ⟨pr2,pr83,trivial⟩ (by decide +kernel)
theorem pr173 : Nat.Prime 173 :=
  prime 173 2 8 [2, 2, 43] ⟨pr2,pr2,pr43,trivial⟩ (by decide +kernel)
theorem pr181 : Nat.Prime 181 :=
  prime 181 2 8 [2, 2, 3, 3, 5] ⟨pr2,pr2,pr3,pr3,pr5,trivial⟩ (by decide +kernel)
theorem pr191 : Nat.Prime 191 :=
  prime 191 19 8 [2, 5, 19] ⟨pr2,pr5,pr19,trivial⟩ (by decide +kernel)
theorem pr199 : Nat.Prime 199 :=
  prime 199 3 8 [2, 3, 3, 11] ⟨pr2,pr3,pr3,pr11,trivial⟩ (by decide +kernel)
theorem pr211 : Nat.Prime 211 :=
  prime 211 2 8 [2, 3, 5, 7] ⟨pr2,pr3,pr5,pr7,trivial⟩ (by decide +kernel)
theorem pr233 : Nat.Prime 233 :=
  prime 233 3 8 [2, 2, 2, 29] ⟨pr2,pr2,pr2,pr29,trivial⟩ (by decide +kernel)
theorem pr239 : Nat.Prime 239 :=
  prime 239 7 8 [2, 7, 17] ⟨pr2,pr7,pr17,trivial⟩ (by decide +kernel)
theorem pr241 : Nat.Prime 241 :=
  prime 241 7 8 [2, 2, 2, 2, 3, 5] ⟨pr2,pr2,pr2,pr2,pr3,pr5,trivial⟩ (by decide +kernel)
theorem pr263 : Nat.Prime 263 :=
  prime 263 5 9 [2, 131] ⟨pr2,pr131,trivial⟩ (by decide +kernel)
theorem pr271 : Nat.Prime 271 :=
  prime 271 6 9 [2, 3, 3, 3, 5] ⟨pr2,pr3,pr3,pr3,pr5,trivial⟩ (by decide +kernel)
theorem pr277 : Nat.Prime 277 :=
  prime 277 5 9 [2, 2, 3, 23] ⟨pr2,pr2,pr3,pr23,trivial⟩ (by decide +kernel)
theorem pr283 : Nat.Prime 283 :=
  prime 283 3 9 [2, 3, 47] ⟨pr2,pr3,pr47,trivial⟩ (by decide +kernel)
theorem pr307 : Nat.Prime 307 :=
  prime 307 5 9 [2, 3, 3, 17] ⟨pr2,pr3,pr3,pr17,trivial⟩ (by decide +kernel)
theorem pr317 : Nat.Prime 317 :=
  prime 317 2 9 [2, 2, 79] ⟨pr2,pr2,pr79,trivial⟩ (by decide +kernel)
theorem pr347 : Nat.Prime 347 :=
  prime 347 2 9 [2, 173] ⟨pr2,pr173,trivial⟩ (by decide +kernel)
theorem pr349 : Nat.Prime 349 :=
  prime 349 2 9 [2, 2, 3, 29] ⟨pr2,pr2,pr3,pr29,trivial⟩ (by decide +kernel)
theorem pr443 : Nat.Prime 443 :=
  prime 443 2 9 [2, 13, 17] ⟨pr2,pr13,pr17,trivial⟩ (by decide +kernel)
theorem pr457 : Nat.Prime 457 :=
  prime 457 13 9 [2, 2, 2, 3, 19] ⟨pr2,pr2,pr2,pr3,pr19,trivial⟩ (by decide +kernel)
theorem pr467 : Nat.Prime 467 :=
  prime 467 2 9 [2, 233] ⟨pr2,pr233,trivial⟩ (by decide +kernel)
theorem pr479 : Nat.Prime 479 :=
  prime 479 13 9 [2, 239] ⟨pr2,pr239,trivial⟩ (by decide +kernel)
theorem pr499 : Nat.Prime 499 :=
  prime 499 7 9 [2, 3, 83] ⟨pr2,pr3,pr83,trivial⟩ (by decide +kernel)
theorem pr569 : Nat.Prime 569 :=
  prime 569 3 10 [2, 2, 2, 71] ⟨pr2,pr2,pr2,pr71,trivial⟩ (by decide +kernel)
theorem pr677 : Nat.Prime 677 :=
  prime 677 2 10 [2, 2, 13, 13] ⟨pr2,pr2,pr13,pr13,trivial⟩ (by decide +kernel)
theorem pr683 : Nat.Prime 683 :=
  prime 683 5 10 [2, 11, 31] ⟨pr2,pr11,pr31,trivial⟩ (by decide +kernel)
theorem pr751 : Nat.Prime 751 :=
  prime 751 3 10 [2, 3, 5, 5, 5] ⟨pr2,pr3,pr5,pr5,pr5,trivial⟩ (by decide +kernel)
theorem pr769 : Nat.Prime 769 :=
  prime 769 11 10 [2, 2, 2, 2, 2, 2, 2, 2, 3] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr3,trivial⟩ (by decide +kernel)
theorem pr797 : Nat.Prime 797 :=
  prime 797 2 10 [2, 2, 199] ⟨pr2,pr2,pr199,trivial⟩ (by decide +kernel)
theorem pr811 : Nat.Prime 811 :=
  prime 811 3 10 [2, 3, 3, 3, 3, 5] ⟨pr2,pr3,pr3,pr3,pr3,pr5,trivial⟩ (by decide +kernel)
theorem pr823 : Nat.Prime 823 :=
  prime 823 3 10 [2, 3, 137] ⟨pr2,pr3,pr137,trivial⟩ (by decide +kernel)
theorem pr887 : Nat.Prime 887 :=
  prime 887 5 10 [2, 443] ⟨pr2,pr443,trivial⟩ (by decide +kernel)
theorem pr941 : Nat.Prime 941 :=
  prime 941 2 10 [2, 2, 5, 47] ⟨pr2,pr2,pr5,pr47,trivial⟩ (by decide +kernel)
theorem pr971 : Nat.Prime 971 :=
  prime 971 6 10 [2, 5, 97] ⟨pr2,pr5,pr97,trivial⟩ (by decide +kernel)
theorem pr991 : Nat.Prime 991 :=
  prime 991 6 10 [2, 3, 3, 5, 11] ⟨pr2,pr3,pr3,pr5,pr11,trivial⟩ (by decide +kernel)
theorem pr997 : Nat.Prime 997 :=
  prime 997 7 10 [2, 2, 3, 83] ⟨pr2,pr2,pr3,pr83,trivial⟩ (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 :=
  prime 1021 10 10 [2, 2, 3, 5, 17] ⟨pr2,pr2,pr3,pr5,pr17,trivial⟩ (by decide +kernel)
theorem pr1061 : Nat.Prime 1061 :=
  prime 1061 2 11 [2, 2, 5, 53] ⟨pr2,pr2,pr5,pr53,trivial⟩ (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 :=
  prime 1063 3 11 [2, 3, 3, 59] ⟨pr2,pr3,pr3,pr59,trivial⟩ (by decide +kernel)
theorem pr1069 : Nat.Prime 1069 :=
  prime 1069 6 11 [2, 2, 3, 89] ⟨pr2,pr2,pr3,pr89,trivial⟩ (by decide +kernel)
theorem pr1151 : Nat.Prime 1151 :=
  prime 1151 17 11 [2, 5, 5, 23] ⟨pr2,pr5,pr5,pr23,trivial⟩ (by decide +kernel)
theorem pr1181 : Nat.Prime 1181 :=
  prime 1181 7 11 [2, 2, 5, 59] ⟨pr2,pr2,pr5,pr59,trivial⟩ (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 :=
  prime 1361 3 11 [2, 2, 2, 2, 5, 17] ⟨pr2,pr2,pr2,pr2,pr5,pr17,trivial⟩ (by decide +kernel)
theorem pr1367 : Nat.Prime 1367 :=
  prime 1367 5 11 [2, 683] ⟨pr2,pr683,trivial⟩ (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 :=
  prime 1373 2 11 [2, 2, 7, 7, 7] ⟨pr2,pr2,pr7,pr7,pr7,trivial⟩ (by decide +kernel)
theorem pr1451 : Nat.Prime 1451 :=
  prime 1451 2 11 [2, 5, 5, 29] ⟨pr2,pr5,pr5,pr29,trivial⟩ (by decide +kernel)
theorem pr1567 : Nat.Prime 1567 :=
  prime 1567 3 11 [2, 3, 3, 3, 29] ⟨pr2,pr3,pr3,pr3,pr29,trivial⟩ (by decide +kernel)
theorem pr1699 : Nat.Prime 1699 :=
  prime 1699 3 11 [2, 3, 283] ⟨pr2,pr3,pr283,trivial⟩ (by decide +kernel)
theorem pr2003 : Nat.Prime 2003 :=
  prime 2003 5 11 [2, 7, 11, 13] ⟨pr2,pr7,pr11,pr13,trivial⟩ (by decide +kernel)
theorem pr2029 : Nat.Prime 2029 :=
  prime 2029 2 11 [2, 2, 3, 13, 13] ⟨pr2,pr2,pr3,pr13,pr13,trivial⟩ (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 :=
  prime 2339 2 12 [2, 7, 167] ⟨pr2,pr7,pr167,trivial⟩ (by decide +kernel)
theorem pr2689 : Nat.Prime 2689 :=
  prime 2689 19 12 [2, 2, 2, 2, 2, 2, 2, 3, 7] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr3,pr7,trivial⟩ (by decide +kernel)
theorem pr2777 : Nat.Prime 2777 :=
  prime 2777 3 12 [2, 2, 2, 347] ⟨pr2,pr2,pr2,pr347,trivial⟩ (by decide +kernel)
theorem pr2803 : Nat.Prime 2803 :=
  prime 2803 2 12 [2, 3, 467] ⟨pr2,pr3,pr467,trivial⟩ (by decide +kernel)
theorem pr2897 : Nat.Prime 2897 :=
  prime 2897 3 12 [2, 2, 2, 2, 181] ⟨pr2,pr2,pr2,pr2,pr181,trivial⟩ (by decide +kernel)
theorem pr3187 : Nat.Prime 3187 :=
  prime 3187 2 12 [2, 3, 3, 3, 59] ⟨pr2,pr3,pr3,pr3,pr59,trivial⟩ (by decide +kernel)
theorem pr3989 : Nat.Prime 3989 :=
  prime 3989 2 12 [2, 2, 997] ⟨pr2,pr2,pr997,trivial⟩ (by decide +kernel)
theorem pr4007 : Nat.Prime 4007 :=
  prime 4007 5 12 [2, 2003] ⟨pr2,pr2003,trivial⟩ (by decide +kernel)
theorem pr4013 : Nat.Prime 4013 :=
  prime 4013 2 12 [2, 2, 17, 59] ⟨pr2,pr2,pr17,pr59,trivial⟩ (by decide +kernel)
theorem pr4507 : Nat.Prime 4507 :=
  prime 4507 2 13 [2, 3, 751] ⟨pr2,pr3,pr751,trivial⟩ (by decide +kernel)
theorem pr4603 : Nat.Prime 4603 :=
  prime 4603 2 13 [2, 3, 13, 59] ⟨pr2,pr3,pr13,pr59,trivial⟩ (by decide +kernel)
theorem pr4657 : Nat.Prime 4657 :=
  prime 4657 15 13 [2, 2, 2, 2, 3, 97] ⟨pr2,pr2,pr2,pr2,pr3,pr97,trivial⟩ (by decide +kernel)
theorem pr5023 : Nat.Prime 5023 :=
  prime 5023 3 13 [2, 3, 3, 3, 3, 31] ⟨pr2,pr3,pr3,pr3,pr3,pr31,trivial⟩ (by decide +kernel)
theorem pr5779 : Nat.Prime 5779 :=
  prime 5779 2 13 [2, 3, 3, 3, 107] ⟨pr2,pr3,pr3,pr3,pr107,trivial⟩ (by decide +kernel)
theorem pr6073 : Nat.Prime 6073 :=
  prime 6073 10 13 [2, 2, 2, 3, 11, 23] ⟨pr2,pr2,pr2,pr3,pr11,pr23,trivial⟩ (by decide +kernel)
theorem pr6329 : Nat.Prime 6329 :=
  prime 6329 3 13 [2, 2, 2, 7, 113] ⟨pr2,pr2,pr2,pr7,pr113,trivial⟩ (by decide +kernel)
theorem pr6379 : Nat.Prime 6379 :=
  prime 6379 2 13 [2, 3, 1063] ⟨pr2,pr3,pr1063,trivial⟩ (by decide +kernel)
theorem pr7589 : Nat.Prime 7589 :=
  prime 7589 2 13 [2, 2, 7, 271] ⟨pr2,pr2,pr7,pr271,trivial⟩ (by decide +kernel)
theorem pr8111 : Nat.Prime 8111 :=
  prime 8111 11 13 [2, 5, 811] ⟨pr2,pr5,pr811,trivial⟩ (by decide +kernel)
theorem pr8117 : Nat.Prime 8117 :=
  prime 8117 2 13 [2, 2, 2029] ⟨pr2,pr2,pr2029,trivial⟩ (by decide +kernel)
theorem pr8707 : Nat.Prime 8707 :=
  prime 8707 5 14 [2, 3, 1451] ⟨pr2,pr3,pr1451,trivial⟩ (by decide +kernel)
theorem pr11159 : Nat.Prime 11159 :=
  prime 11159 7 14 [2, 7, 797] ⟨pr2,pr7,pr797,trivial⟩ (by decide +kernel)
theorem pr13633 : Nat.Prime 13633 :=
  prime 13633 5 14 [2, 2, 2, 2, 2, 2, 3, 71] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr3,pr71,trivial⟩ (by decide +kernel)
theorem pr16223 : Nat.Prime 16223 :=
  prime 16223 5 14 [2, 8111] ⟨pr2,pr8111,trivial⟩ (by decide +kernel)
theorem pr16453 : Nat.Prime 16453 :=
  prime 16453 2 15 [2, 2, 3, 3, 457] ⟨pr2,pr2,pr3,pr3,pr457,trivial⟩ (by decide +kernel)
theorem pr23189 : Nat.Prime 23189 :=
  prime 23189 2 15 [2, 2, 11, 17, 31] ⟨pr2,pr2,pr11,pr17,pr31,trivial⟩ (by decide +kernel)
theorem pr24043 : Nat.Prime 24043 :=
  prime 24043 2 15 [2, 3, 4007] ⟨pr2,pr3,pr4007,trivial⟩ (by decide +kernel)
theorem pr33083 : Nat.Prime 33083 :=
  prime 33083 2 16 [2, 7, 17, 139] ⟨pr2,pr7,pr17,pr139,trivial⟩ (by decide +kernel)
theorem pr37813 : Nat.Prime 37813 :=
  prime 37813 2 16 [2, 2, 3, 23, 137] ⟨pr2,pr2,pr3,pr23,pr137,trivial⟩ (by decide +kernel)
theorem pr49201 : Nat.Prime 49201 :=
  prime 49201 7 16 [2, 2, 2, 2, 3, 5, 5, 41] ⟨pr2,pr2,pr2,pr2,pr3,pr5,pr5,pr41,trivial⟩ (by decide +kernel)
theorem pr50033 : Nat.Prime 50033 :=
  prime 50033 5 16 [2, 2, 2, 2, 53, 59] ⟨pr2,pr2,pr2,pr2,pr53,pr59,trivial⟩ (by decide +kernel)
theorem pr50231 : Nat.Prime 50231 :=
  prime 50231 11 16 [2, 5, 5023] ⟨pr2,pr5,pr5023,trivial⟩ (by decide +kernel)
theorem pr53279 : Nat.Prime 53279 :=
  prime 53279 7 16 [2, 17, 1567] ⟨pr2,pr17,pr1567,trivial⟩ (by decide +kernel)
theorem pr55633 : Nat.Prime 55633 :=
  prime 55633 5 16 [2, 2, 2, 2, 3, 19, 61] ⟨pr2,pr2,pr2,pr2,pr3,pr19,pr61,trivial⟩ (by decide +kernel)
theorem pr57487 : Nat.Prime 57487 :=
  prime 57487 6 16 [2, 3, 11, 13, 67] ⟨pr2,pr3,pr11,pr13,pr67,trivial⟩ (by decide +kernel)
theorem pr87071 : Nat.Prime 87071 :=
  prime 87071 17 17 [2, 5, 8707] ⟨pr2,pr5,pr8707,trivial⟩ (by decide +kernel)
theorem pr88661 : Nat.Prime 88661 :=
  prime 88661 2 17 [2, 2, 5, 11, 13, 31] ⟨pr2,pr2,pr5,pr11,pr13,pr31,trivial⟩ (by decide +kernel)
theorem pr95267 : Nat.Prime 95267 :=
  prime 95267 2 17 [2, 19, 23, 109] ⟨pr2,pr19,pr23,pr109,trivial⟩ (by decide +kernel)
theorem pr98369 : Nat.Prime 98369 :=
  prime 98369 3 17 [2, 2, 2, 2, 2, 2, 29, 53] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr29,pr53,trivial⟩ (by decide +kernel)
theorem pr117809 : Nat.Prime 117809 :=
  prime 117809 3 17 [2, 2, 2, 2, 37, 199] ⟨pr2,pr2,pr2,pr2,pr37,pr199,trivial⟩ (by decide +kernel)
theorem pr132109 : Nat.Prime 132109 :=
  prime 132109 2 18 [2, 2, 3, 101, 109] ⟨pr2,pr2,pr3,pr101,pr109,trivial⟩ (by decide +kernel)
theorem pr151253 : Nat.Prime 151253 :=
  prime 151253 2 18 [2, 2, 37813] ⟨pr2,pr2,pr37813,trivial⟩ (by decide +kernel)
theorem pr156227 : Nat.Prime 156227 :=
  prime 156227 2 18 [2, 7, 11159] ⟨pr2,pr7,pr11159,trivial⟩ (by decide +kernel)
theorem pr177323 : Nat.Prime 177323 :=
  prime 177323 2 18 [2, 88661] ⟨pr2,pr88661,trivial⟩ (by decide +kernel)
theorem pr180281 : Nat.Prime 180281 :=
  prime 180281 3 18 [2, 2, 2, 5, 4507] ⟨pr2,pr2,pr2,pr5,pr4507,trivial⟩ (by decide +kernel)
theorem pr196739 : Nat.Prime 196739 :=
  prime 196739 2 18 [2, 98369] ⟨pr2,pr98369,trivial⟩ (by decide +kernel)
theorem pr302507 : Nat.Prime 302507 :=
  prime 302507 2 19 [2, 151253] ⟨pr2,pr151253,trivial⟩ (by decide +kernel)
theorem pr323201 : Nat.Prime 323201 :=
  prime 323201 3 19 [2, 2, 2, 2, 2, 2, 2, 5, 5, 101] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr2,pr5,pr5,pr101,trivial⟩ (by decide +kernel)
theorem pr392437 : Nat.Prime 392437 :=
  prime 392437 2 19 [2, 2, 3, 3, 11, 991] ⟨pr2,pr2,pr3,pr3,pr11,pr991,trivial⟩ (by decide +kernel)
theorem pr393479 : Nat.Prime 393479 :=
  prime 393479 7 19 [2, 196739] ⟨pr2,pr196739,trivial⟩ (by decide +kernel)
theorem pr414311 : Nat.Prime 414311 :=
  prime 414311 7 19 [2, 5, 13, 3187] ⟨pr2,pr5,pr13,pr3187,trivial⟩ (by decide +kernel)
theorem pr417173 : Nat.Prime 417173 :=
  prime 417173 2 19 [2, 2, 7, 47, 317] ⟨pr2,pr2,pr7,pr47,pr317,trivial⟩ (by decide +kernel)
theorem pr465463 : Nat.Prime 465463 :=
  prime 465463 5 19 [2, 3, 3, 19, 1361] ⟨pr2,pr3,pr3,pr19,pr1361,trivial⟩ (by decide +kernel)
theorem pr482483 : Nat.Prime 482483 :=
  prime 482483 5 19 [2, 7, 11, 13, 241] ⟨pr2,pr7,pr11,pr13,pr241,trivial⟩ (by decide +kernel)
theorem pr537743 : Nat.Prime 537743 :=
  prime 537743 5 20 [2, 67, 4013] ⟨pr2,pr67,pr4013,trivial⟩ (by decide +kernel)
theorem pr571603 : Nat.Prime 571603 :=
  prime 571603 2 20 [2, 3, 95267] ⟨pr2,pr3,pr95267,trivial⟩ (by decide +kernel)
theorem pr696569 : Nat.Prime 696569 :=
  prime 696569 3 20 [2, 2, 2, 87071] ⟨pr2,pr2,pr2,pr87071,trivial⟩ (by decide +kernel)
theorem pr704999 : Nat.Prime 704999 :=
  prime 704999 7 20 [2, 7, 37, 1361] ⟨pr2,pr7,pr37,pr1361,trivial⟩ (by decide +kernel)
theorem pr786959 : Nat.Prime 786959 :=
  prime 786959 17 20 [2, 393479] ⟨pr2,pr393479,trivial⟩ (by decide +kernel)
theorem pr1476031 : Nat.Prime 1476031 :=
  prime 1476031 6 21 [2, 3, 5, 49201] ⟨pr2,pr3,pr5,pr49201,trivial⟩ (by decide +kernel)
theorem pr1529963 : Nat.Prime 1529963 :=
  prime 1529963 2 21 [2, 7, 103, 1061] ⟨pr2,pr7,pr103,pr1061,trivial⟩ (by decide +kernel)
theorem pr1798631 : Nat.Prime 1798631 :=
  prime 1798631 14 21 [2, 5, 131, 1373] ⟨pr2,pr5,pr131,pr1373,trivial⟩ (by decide +kernel)
theorem pr1815043 : Nat.Prime 1815043 :=
  prime 1815043 2 21 [2, 3, 302507] ⟨pr2,pr3,pr302507,trivial⟩ (by decide +kernel)
theorem pr3597263 : Nat.Prime 3597263 :=
  prime 3597263 5 22 [2, 1798631] ⟨pr2,pr1798631,trivial⟩ (by decide +kernel)
theorem pr10585639 : Nat.Prime 10585639 :=
  prime 10585639 3 24 [2, 3, 3, 7, 29, 2897] ⟨pr2,pr3,pr3,pr7,pr29,pr2897,trivial⟩ (by decide +kernel)
theorem pr16789771 : Nat.Prime 16789771 :=
  prime 16789771 3 25 [2, 3, 3, 5, 23, 8111] ⟨pr2,pr3,pr3,pr5,pr23,pr8111,trivial⟩ (by decide +kernel)
theorem pr21205043 : Nat.Prime 21205043 :=
  prime 21205043 2 25 [2, 199, 53279] ⟨pr2,pr199,pr53279,trivial⟩ (by decide +kernel)
theorem pr23708431 : Nat.Prime 23708431 :=
  prime 23708431 6 25 [2, 3, 3, 3, 5, 277, 317] ⟨pr2,pr3,pr3,pr3,pr5,pr277,pr317,trivial⟩ (by decide +kernel)
theorem pr37673953 : Nat.Prime 37673953 :=
  prime 37673953 5 26 [2, 2, 2, 2, 2, 3, 392437] ⟨pr2,pr2,pr2,pr2,pr2,pr3,pr392437,trivial⟩ (by decide +kernel)
theorem pr42614617 : Nat.Prime 42614617 :=
  prime 42614617 7 26 [2, 2, 2, 3, 11, 151, 1069] ⟨pr2,pr2,pr2,pr3,pr11,pr151,pr1069,trivial⟩ (by decide +kernel)
theorem pr43653227 : Nat.Prime 43653227 :=
  prime 43653227 2 26 [2, 2689, 8117] ⟨pr2,pr2689,pr8117,trivial⟩ (by decide +kernel)
theorem pr119617769 : Nat.Prime 119617769 :=
  prime 119617769 3 27 [2, 2, 2, 19, 786959] ⟨pr2,pr2,pr2,pr19,pr786959,trivial⟩ (by decide +kernel)
theorem pr142662539 : Nat.Prime 142662539 :=
  prime 142662539 2 28 [2, 17, 17, 53, 4657] ⟨pr2,pr17,pr17,pr53,pr4657,trivial⟩ (by decide +kernel)
theorem pr263732017 : Nat.Prime 263732017 :=
  prime 263732017 5 28 [2, 2, 2, 2, 3, 17, 323201] ⟨pr2,pr2,pr2,pr2,pr3,pr17,pr323201,trivial⟩ (by decide +kernel)
theorem pr304564327 : Nat.Prime 304564327 :=
  prime 304564327 3 29 [2, 3, 11, 199, 23189] ⟨pr2,pr3,pr11,pr199,pr23189,trivial⟩ (by decide +kernel)
theorem pr376547401 : Nat.Prime 376547401 :=
  prime 376547401 7 29 [2, 2, 2, 3, 3, 3, 5, 5, 103, 677] ⟨pr2,pr2,pr2,pr3,pr3,pr3,pr5,pr5,pr103,pr677,trivial⟩ (by decide +kernel)
theorem pr1027661207 : Nat.Prime 1027661207 :=
  prime 1027661207 5 30 [2, 11, 13, 23, 156227] ⟨pr2,pr11,pr13,pr23,pr156227,trivial⟩ (by decide +kernel)
theorem pr1103261857 : Nat.Prime 1103261857 :=
  prime 1103261857 5 31 [2, 2, 2, 2, 2, 3, 37, 263, 1181] ⟨pr2,pr2,pr2,pr2,pr2,pr3,pr37,pr263,pr1181,trivial⟩ (by decide +kernel)
theorem pr1285867763 : Nat.Prime 1285867763 :=
  prime 1285867763 2 31 [2, 23, 1699, 16453] ⟨pr2,pr23,pr1699,pr16453,trivial⟩ (by decide +kernel)
theorem pr1582392103 : Nat.Prime 1582392103 :=
  prime 1582392103 17 31 [2, 3, 263732017] ⟨pr2,pr3,pr263732017,trivial⟩ (by decide +kernel)
theorem pr1971063973 : Nat.Prime 1971063973 :=
  prime 1971063973 6 31 [2, 2, 3, 3, 113, 499, 971] ⟨pr2,pr2,pr3,pr3,pr113,pr499,pr971,trivial⟩ (by decide +kernel)
theorem pr3218306263 : Nat.Prime 3218306263 :=
  prime 3218306263 3 32 [2, 3, 29, 157, 117809] ⟨pr2,pr3,pr29,pr157,pr117809,trivial⟩ (by decide +kernel)
theorem pr3450829637 : Nat.Prime 3450829637 :=
  prime 3450829637 2 32 [2, 2, 43, 349, 57487] ⟨pr2,pr2,pr43,pr349,pr57487,trivial⟩ (by decide +kernel)
theorem pr6552433669 : Nat.Prime 6552433669 :=
  prime 6552433669 22 33 [2, 2, 3, 11, 31, 211, 7589] ⟨pr2,pr2,pr3,pr11,pr31,pr211,pr7589,trivial⟩ (by decide +kernel)
theorem pr7659949019 : Nat.Prime 7659949019 :=
  prime 7659949019 2 33 [2, 307, 769, 16223] ⟨pr2,pr307,pr769,pr16223,trivial⟩ (by decide +kernel)
theorem pr9494352619 : Nat.Prime 9494352619 :=
  prime 9494352619 10 34 [2, 3, 1582392103] ⟨pr2,pr3,pr1582392103,trivial⟩ (by decide +kernel)
theorem pr14911091071 : Nat.Prime 14911091071 :=
  prime 14911091071 3 34 [2, 3, 5, 2803, 177323] ⟨pr2,pr3,pr5,pr2803,pr177323,trivial⟩ (by decide +kernel)
theorem pr15319898039 : Nat.Prime 15319898039 :=
  prime 15319898039 31 34 [2, 7659949019] ⟨pr2,pr7659949019,trivial⟩ (by decide +kernel)
theorem pr16187211713 : Nat.Prime 16187211713 :=
  prime 16187211713 3 34 [2, 2, 2, 2, 2, 2, 7, 43, 823, 1021] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr7,pr43,pr823,pr1021,trivial⟩ (by decide +kernel)
theorem pr27208261103 : Nat.Prime 27208261103 :=
  prime 27208261103 5 35 [2, 11, 11, 23, 31, 137, 1151] ⟨pr2,pr11,pr11,pr23,pr31,pr137,pr1151,trivial⟩ (by decide +kernel)
theorem pr36585721103 : Nat.Prime 36585721103 :=
  prime 36585721103 5 36 [2, 7, 89, 4603, 6379] ⟨pr2,pr7,pr89,pr4603,pr6379,trivial⟩ (by decide +kernel)
theorem pr41403575287 : Nat.Prime 41403575287 :=
  prime 41403575287 3 36 [2, 3, 3, 137, 16789771] ⟨pr2,pr3,pr3,pr137,pr16789771,trivial⟩ (by decide +kernel)
theorem pr41549530577 : Nat.Prime 41549530577 :=
  prime 41549530577 3 36 [2, 2, 2, 2, 71, 5779, 6329] ⟨pr2,pr2,pr2,pr2,pr71,pr5779,pr6329,trivial⟩ (by decide +kernel)
theorem pr59576140279 : Nat.Prime 59576140279 :=
  prime 59576140279 6 36 [2, 3, 3, 3, 1103261857] ⟨pr2,pr3,pr3,pr3,pr1103261857,trivial⟩ (by decide +kernel)
theorem pr97586540339 : Nat.Prime 97586540339 :=
  prime 97586540339 2 37 [2, 7, 19, 2777, 132109] ⟨pr2,pr7,pr19,pr2777,pr132109,trivial⟩ (by decide +kernel)
theorem pr122559184313 : Nat.Prime 122559184313 :=
  prime 122559184313 3 37 [2, 2, 2, 15319898039] ⟨pr2,pr2,pr2,pr15319898039,trivial⟩ (by decide +kernel)
theorem pr133009850551 : Nat.Prime 133009850551 :=
  prime 133009850551 6 37 [2, 3, 5, 5, 19, 67, 696569] ⟨pr2,pr3,pr5,pr5,pr19,pr67,pr696569,trivial⟩ (by decide +kernel)
theorem pr235658832011 : Nat.Prime 235658832011 :=
  prime 235658832011 2 38 [2, 5, 7, 79, 42614617] ⟨pr2,pr5,pr7,pr79,pr42614617,trivial⟩ (by decide +kernel)
theorem pr256530917449 : Nat.Prime 256530917449 :=
  prime 256530917449 23 38 [2, 2, 2, 3, 3, 13, 151, 1815043] ⟨pr2,pr2,pr2,pr3,pr3,pr13,pr151,pr1815043,trivial⟩ (by decide +kernel)
theorem pr338816426203 : Nat.Prime 338816426203 :=
  prime 338816426203 2 39 [2, 3, 3, 3, 3, 1367, 1529963] ⟨pr2,pr3,pr3,pr3,pr3,pr1367,pr1529963,trivial⟩ (by decide +kernel)
theorem pr428708252501 : Nat.Prime 428708252501 :=
  prime 428708252501 2 39 [2, 2, 5, 5, 5, 5, 11, 17, 151, 6073] ⟨pr2,pr2,pr5,pr5,pr5,pr5,pr11,pr17,pr151,pr6073,trivial⟩ (by decide +kernel)
theorem pr1190518323847 : Nat.Prime 1190518323847 :=
  prime 1190518323847 3 41 [2, 3, 17, 263, 887, 50033] ⟨pr2,pr3,pr17,pr263,pr887,pr50033,trivial⟩ (by decide +kernel)
theorem pr1310614409287 : Nat.Prime 1310614409287 :=
  prime 1310614409287 3 41 [2, 3, 3, 3, 3, 7, 13, 191, 465463] ⟨pr2,pr3,pr3,pr3,pr3,pr7,pr13,pr191,pr465463,trivial⟩ (by decide +kernel)
theorem pr2031254437391 : Nat.Prime 2031254437391 :=
  prime 2031254437391 14 41 [2, 5, 31, 6552433669] ⟨pr2,pr5,pr31,pr6552433669,trivial⟩ (by decide +kernel)
theorem pr2769840004229 : Nat.Prime 2769840004229 :=
  prime 2769840004229 2 42 [2, 2, 11, 83, 13633, 55633] ⟨pr2,pr2,pr11,pr83,pr13633,pr55633,trivial⟩ (by decide +kernel)
theorem pr6151140450941 : Nat.Prime 6151140450941 :=
  prime 6151140450941 3 43 [2, 2, 5, 19, 16187211713] ⟨pr2,pr2,pr5,pr19,pr16187211713,trivial⟩ (by decide +kernel)
theorem pr7143109943083 : Nat.Prime 7143109943083 :=
  prime 7143109943083 2 43 [2, 3, 1190518323847] ⟨pr2,pr3,pr1190518323847,trivial⟩ (by decide +kernel)
theorem pr9666449884739 : Nat.Prime 9666449884739 :=
  prime 9666449884739 2 44 [2, 67, 163, 823, 537743] ⟨pr2,pr67,pr163,pr823,pr537743,trivial⟩ (by decide +kernel)
theorem pr13821664544729 : Nat.Prime 13821664544729 :=
  prime 13821664544729 3 44 [2, 2, 2, 29, 59576140279] ⟨pr2,pr2,pr2,pr29,pr59576140279,trivial⟩ (by decide +kernel)
theorem pr14221746307903 : Nat.Prime 14221746307903 :=
  prime 14221746307903 6 44 [2, 3, 7, 73, 149, 941, 33083] ⟨pr2,pr3,pr7,pr73,pr149,pr941,pr33083,trivial⟩ (by decide +kernel)
theorem pr27643329089459 : Nat.Prime 27643329089459 :=
  prime 27643329089459 2 45 [2, 13821664544729] ⟨pr2,pr13821664544729,trivial⟩ (by decide +kernel)
theorem pr295254741645169 : Nat.Prime 295254741645169 :=
  prime 295254741645169 7 49 [2, 2, 2, 2, 3, 6151140450941] ⟨pr2,pr2,pr2,pr2,pr3,pr6151140450941,trivial⟩ (by decide +kernel)
theorem pr326151712311419 : Nat.Prime 326151712311419 :=
  prime 326151712311419 2 49 [2, 7, 43, 157, 3450829637] ⟨pr2,pr7,pr43,pr157,pr3450829637,trivial⟩ (by decide +kernel)
theorem pr4539203116476097 : Nat.Prime 4539203116476097 :=
  prime 4539203116476097 5 53 [2, 2, 2, 2, 2, 2, 3, 569, 41549530577] ⟨pr2,pr2,pr2,pr2,pr2,pr2,pr3,pr569,pr41549530577,trivial⟩ (by decide +kernel)
theorem pr4739588610070999 : Nat.Prime 4739588610070999 :=
  prime 4739588610070999 17 53 [2, 3, 479, 991, 3989, 417173] ⟨pr2,pr3,pr479,pr991,pr3989,pr417173,trivial⟩ (by decide +kernel)
theorem pr27235218698856583 : Nat.Prime 27235218698856583 :=
  prime 27235218698856583 6 55 [2, 3, 4539203116476097] ⟨pr2,pr3,pr4539203116476097,trivial⟩ (by decide +kernel)
theorem pr46369537800574061 : Nat.Prime 46369537800574061 :=
  prime 46369537800574061 2 56 [2, 2, 5, 29, 61, 1310614409287] ⟨pr2,pr2,pr5,pr29,pr61,pr1310614409287,trivial⟩ (by decide +kernel)
theorem pr266277184618642513 : Nat.Prime 266277184618642513 :=
  prime 266277184618642513 5 58 [2, 2, 2, 2, 3, 7, 2339, 338816426203] ⟨pr2,pr2,pr2,pr2,pr3,pr7,pr2339,pr338816426203,trivial⟩ (by decide +kernel)
theorem pr815503969014863899 : Nat.Prime 815503969014863899 :=
  prime 815503969014863899 2 60 [2, 3, 7, 11, 11, 79, 2031254437391] ⟨pr2,pr3,pr7,pr11,pr11,pr79,pr2031254437391,trivial⟩ (by decide +kernel)
theorem pr17574294184830405859 : Nat.Prime 17574294184830405859 :=
  prime 17574294184830405859 3 64 [2, 3, 11, 266277184618642513] ⟨pr2,pr3,pr11,pr266277184618642513,trivial⟩ (by decide +kernel)
theorem multiple5 : Nat.Prime 571603 ∧ ∀ H : ℕ, 571603 ∣ H → SumOfRPowerful 3 (5*H^3) :=
  ⟨pr571603, certify 5 4 571603 6 19680 22439 697960 132371 (1) 1 1 1317 77 (by decide +kernel)⟩
#print axioms multiple5
theorem multiple6 : Nat.Prime 24043 ∧ ∀ H : ℕ, 24043 ∣ H → SumOfRPowerful 3 (6*H^3) :=
  ⟨pr24043, certify 6 7 24043 3 4063 6701 40541 1897 (-1) 1 1 79 18 (by decide +kernel)⟩
#print axioms multiple6
theorem multiple7 : Nat.Prime 50231 ∧ ∀ H : ℕ, 50231 ∣ H → SumOfRPowerful 3 (7*H^3) :=
  ⟨pr50231, certify 7 8 50231 6 13894 5681 86794 3832 (-1) 1 1 137 29 (by decide +kernel)⟩
#print axioms multiple7
theorem multiple12 : Nat.Prime 1476031 ∧ ∀ H : ℕ, 1476031 ∣ H → SumOfRPowerful 3 (12*H^3) :=
  ⟨pr1476031, certify 12 13 1476031 3 206631 142469 2713169 86687 (-1) 1 1 409 50 (by decide +kernel)⟩
#print axioms multiple12
theorem multiple13 : Nat.Prime 180281 ∧ ∀ H : ℕ, 180281 ∣ H → SumOfRPowerful 3 (13*H^3) :=
  ⟨pr180281, certify 13 14 180281 12 27544 11981 333544 10054 (-1) 1 1 271 31 (by decide +kernel)⟩
#print axioms multiple13
theorem multiple14 : Nat.Prime 23708431 ∧ ∀ H : ℕ, 23708431 ∣ H → SumOfRPowerful 3 (14*H^3) :=
  ⟨pr23708431, certify 14 13 23708431 3 77909 69751 25480351 1812367 (1) 1 1 5191 30 (by decide +kernel)⟩
#print axioms multiple14
theorem multiple15 : Nat.Prime 482483 ∧ ∀ H : ℕ, 482483 ∣ H → SumOfRPowerful 3 (15*H^3) :=
  ⟨pr482483, certify 15 16 482483 6 49078 43229 902122 24386 (-1) 1 1 297 29 (by decide +kernel)⟩
#print axioms multiple15
theorem multiple20 : Nat.Prime 142662539 ∧ ∀ H : ℕ, 142662539 ∣ H → SumOfRPowerful 3 (20*H^3) :=
  ⟨pr142662539, certify 20 19 142662539 3 216885 192407 150029795 7487013 (1) 1 1 12479 34 (by decide +kernel)⟩
#print axioms multiple20
theorem multiple21 : Nat.Prime 414311 ∧ ∀ H : ℕ, 414311 ∣ H → SumOfRPowerful 3 (21*H^3) :=
  ⟨pr414311, certify 21 22 414311 12 31936 25403 789808 16226 (-1) 1 1 327 23 (by decide +kernel)⟩
#print axioms multiple21
theorem multiple22 : Nat.Prime 704999 ∧ ∀ H : ℕ, 704999 ∣ H → SumOfRPowerful 3 (22*H^3) :=
  ⟨pr704999, certify 22 23 704999 3 34483 58785 1346897 26597 (-1) 1 1 211 14 (by decide +kernel)⟩
#print axioms multiple22
theorem multiple23 : Nat.Prime 119617769 ∧ ∀ H : ℕ, 119617769 ∣ H → SumOfRPowerful 3 (23*H^3) :=
  ⟨pr119617769, certify 23 22 119617769 192 95546 159199 124967414 5425592 (1) 1 1 90869 185 (by decide +kernel)⟩
#print axioms multiple23
theorem multiple31 : Nat.Prime 21205043 ∧ ∀ H : ℕ, 21205043 ∣ H → SumOfRPowerful 3 (31*H^3) :=
  ⟨pr21205043, certify 31 32 21205043 6 1629318 379117 41056442 599894 (-1) 1 1 1341 65 (by decide +kernel)⟩
#print axioms multiple31
theorem multiple38 : Nat.Prime 3218306263 ∧ ∀ H : ℕ, 3218306263 ∣ H → SumOfRPowerful 3 (38*H^3) :=
  ⟨pr3218306263, certify 38 37 3218306263 3 251933 2141647 3304475143 86916559 (1) 1 1 58021 42 (by decide +kernel)⟩
#print axioms multiple38
theorem multiple39 : Nat.Prime 3597263 ∧ ∀ H : ℕ, 3597263 ∣ H → SumOfRPowerful 3 (39*H^3) :=
  ⟨pr3597263, certify 39 40 3597263 6 82206 189817 7011634 83131 (-1) 1 1 503 19 (by decide +kernel)⟩
#print axioms multiple39
theorem multiple46 : Nat.Prime 10585639 ∧ ∀ H : ℕ, 10585639 ∣ H → SumOfRPowerful 3 (46*H^3) :=
  ⟨pr10585639, certify 46 47 10585639 3 339139 341297 20714417 210749 (-1) 1 1 557 18 (by decide +kernel)⟩
#print axioms multiple46
theorem multiple47 : Nat.Prime 41403575287 ∧ ∀ H : ℕ, 41403575287 ∣ H → SumOfRPowerful 3 (47*H^3) :=
  ⟨pr41403575287, certify 47 46 41403575287 24 10049988 9802537 42296938912 899646147 (1) 1 1 586039 275 (by decide +kernel)⟩
#print axioms multiple47
theorem multiple53 : Nat.Prime 36585721103 ∧ ∀ H : ℕ, 36585721103 ∣ H → SumOfRPowerful 3 (53*H^3) :=
  ⟨pr36585721103, certify 53 52 36585721103 6 1120756 12584035 37284665444 703308006 (1) 1 1 274869 101 (by decide +kernel)⟩
#print axioms multiple53
theorem multiple58 : Nat.Prime 37673953 ∧ ∀ H : ℕ, 37673953 ∣ H → SumOfRPowerful 3 (58*H^3) :=
  ⟨pr37673953, certify 58 59 37673953 3 1255057 671327 74056319 605891 (-1) 1 1 931 24 (by decide +kernel)⟩
#print axioms multiple58
theorem multiple69 : Nat.Prime 376547401 ∧ ∀ H : ℕ, 376547401 ∣ H → SumOfRPowerful 3 (69*H^3) :=
  ⟨pr376547401, certify 69 70 376547401 12 11623582 4590629 742233158 5147617 (-1) 1 1 5389 117 (by decide +kernel)⟩
#print axioms multiple69
theorem multiple77 : Nat.Prime 97586540339 ∧ ∀ H : ℕ, 97586540339 ∣ H → SumOfRPowerful 3 (77*H^3) :=
  ⟨pr97586540339, certify 77 76 97586540339 6 14798188 2245839 98864842364 1283809162 (1) 1 1 446653 77 (by decide +kernel)⟩
#print axioms multiple77
theorem multiple79 : Nat.Prime 43653227 ∧ ∀ H : ℕ, 43653227 ∣ H → SumOfRPowerful 3 (79*H^3) :=
  ⟨pr43653227, certify 79 80 43653227 6 1300774 343013 86205946 525118 (-1) 1 1 1211 23 (by decide +kernel)⟩
#print axioms multiple79
theorem multiple85 : Nat.Prime 304564327 ∧ ∀ H : ℕ, 304564327 ∣ H → SumOfRPowerful 3 (85*H^3) :=
  ⟨pr304564327, certify 85 86 304564327 12 1406472 9258875 601990168 3417430 (-1) 1 1 4413 77 (by decide +kernel)⟩
#print axioms multiple85
theorem multiple95 : Nat.Prime 256530917449 ∧ ∀ H : ℕ, 256530917449 ∣ H → SumOfRPowerful 3 (95*H^3) :=
  ⟨pr256530917449, certify 95 94 256530917449 24 16625592 12613511 259250154028 2728741259 (1) 1 1 1445319 163 (by decide +kernel)⟩
#print axioms multiple95
theorem multiple101 : Nat.Prime 235658832011 ∧ ∀ H : ℕ, 235658832011 ∣ H → SumOfRPowerful 3 (101*H^3) :=
  ⟨pr235658832011, certify 101 100 235658832011 6 15947800 7775711 238007459600 2356351085 (1) 1 1 692269 69 (by decide +kernel)⟩
#print axioms multiple101
theorem multiple103 : Nat.Prime 1027661207 ∧ ∀ H : ℕ, 1027661207 ∣ H → SumOfRPowerful 3 (103*H^3) :=
  ⟨pr1027661207, certify 103 104 1027661207 6 10023782 19714993 2035432618 9595408 (-1) 1 1 5183 75 (by decide +kernel)⟩
#print axioms multiple103
theorem multiple111 : Nat.Prime 1285867763 ∧ ∀ H : ℕ, 1285867763 ∣ H → SumOfRPowerful 3 (111*H^3) :=
  ⟨pr1285867763, certify 111 112 1285867763 6 4275638 30269437 2548635562 11172524 (-1) 1 1 5599 75 (by decide +kernel)⟩
#print axioms multiple111
theorem multiple175 : Nat.Prime 9494352619 ∧ ∀ H : ℕ, 9494352619 ∣ H → SumOfRPowerful 3 (175*H^3) :=
  ⟨pr9494352619, certify 175 176 9494352619 6 134961494 27179973 18880404106 53023927 (-1) 1 1 12011 103 (by decide +kernel)⟩
#print axioms multiple175
theorem multiple196 : Nat.Prime 1971063973 ∧ ∀ H : ℕ, 1971063973 ∣ H → SumOfRPowerful 3 (196*H^3) :=
  ⟨pr1971063973, certify 196 197 1971063973 3 23016053 7050851 3922049211 9852777 (-1) 1 1 3659 28 (by decide +kernel)⟩
#print axioms multiple196
theorem multiple212 : Nat.Prime 9666449884739 ∧ ∀ H : ℕ, 9666449884739 ∣ H → SumOfRPowerful 3 (212*H^3) :=
  ⟨pr9666449884739, certify 212 211 9666449884739 3 49515581 168292639 9712189610939 45811526429 (1) 1 1 3121393 70 (by decide +kernel)⟩
#print axioms multiple212
theorem multiple228 : Nat.Prime 122559184313 ∧ ∀ H : ℕ, 122559184313 ∣ H → SumOfRPowerful 3 (228*H^3) :=
  ⟨pr122559184313, certify 228 229 122559184313 3 1515011833 92900583 244044846535 528171493 (-1) 1 1 26723 176 (by decide +kernel)⟩
#print axioms multiple228
theorem multiple231 : Nat.Prime 27208261103 ∧ ∀ H : ℕ, 27208261103 ∣ H → SumOfRPowerful 3 (231*H^3) :=
  ⟨pr27208261103, certify 231 232 27208261103 6 148310878 204024857 54181293682 115758299 (-1) 1 1 17751 115 (by decide +kernel)⟩
#print axioms multiple231
theorem multiple247 : Nat.Prime 14911091071 ∧ ∀ H : ℕ, 14911091071 ∣ H → SumOfRPowerful 3 (247*H^3) :=
  ⟨pr14911091071, certify 247 248 14911091071 6 174047750 6570457 29701606058 59397068 (-1) 1 1 12665 77 (by decide +kernel)⟩
#print axioms multiple247
theorem multiple327 : Nat.Prime 133009850551 ∧ ∀ H : ℕ, 133009850551 ∣ H → SumOfRPowerful 3 (327*H^3) :=
  ⟨pr133009850551, certify 327 328 133009850551 6 261382574 956406001 265207013474 401805067 (-1) 1 1 33003 151 (by decide +kernel)⟩
#print axioms multiple327
theorem multiple444 : Nat.Prime 2769840004229 ∧ ∀ H : ℕ, 2769840004229 ∣ H → SumOfRPowerful 3 (444*H^3) :=
  ⟨pr2769840004229, certify 444 445 2769840004229 3 13135797973 5551257491 5527212621787 6182366177 (-1) 1 1 91191 308 (by decide +kernel)⟩
#print axioms multiple444
theorem multiple458 : Nat.Prime 4739588610070999 ∧ ∀ H : ℕ, 4739588610070999 ∣ H → SumOfRPowerful 3 (458*H^3) :=
  ⟨pr4739588610070999, certify 458 457 4739588610070999 3 13800565061 8926418119 4749952114401079 10371041319667 (1) 1 1 68970313 330 (by decide +kernel)⟩
#print axioms multiple458
theorem multiple490 : Nat.Prime 14221746307903 ∧ ∀ H : ℕ, 14221746307903 ∣ H → SumOfRPowerful 3 (490*H^3) :=
  ⟨pr14221746307903, certify 490 491 14221746307903 3 10466824803 76486706561 28385484060457 28787765329 (-1) 1 1 197049 602 (by decide +kernel)⟩
#print axioms multiple490
theorem multiple606 : Nat.Prime 428708252501 ∧ ∀ H : ℕ, 428708252501 ∣ H → SumOfRPowerful 3 (606*H^3) :=
  ⟨pr428708252501, certify 606 607 428708252501 3 951254701 1168729883 856002405403 702781331 (-1) 1 1 30729 76 (by decide +kernel)⟩
#print axioms multiple606
theorem multiple662 : Nat.Prime 27235218698856583 ∧ ∀ H : ℕ, 27235218698856583 ∣ H → SumOfRPowerful 3 (662*H^3) :=
  ⟨pr27235218698856583, certify 662 661 27235218698856583 3 60588545645 1808778463 27276400932767863 41202959608975 (1) 1 1 165239141 378 (by decide +kernel)⟩
#print axioms multiple662
theorem multiple860 : Nat.Prime 46369537800574061 ∧ ∀ H : ℕ, 46369537800574061 ∣ H → SumOfRPowerful 3 (860*H^3) :=
  ⟨pr46369537800574061, certify 860 859 46369537800574061 3 12760569555 50129705413 46423497656496605 53980762410127 (1) 1 1 215544867 292 (by decide +kernel)⟩
#print axioms multiple860
theorem multiple975 : Nat.Prime 7143109943083 ∧ ∀ H : ℕ, 7143109943083 ∣ H → SumOfRPowerful 3 (975*H^3) :=
  ⟨pr7143109943083, certify 975 976 7143109943083 6 1859857958 20103918757 14271572354042 7296256318 (-1) 1 1 139899 215 (by decide +kernel)⟩
#print axioms multiple975
theorem multiple1167 : Nat.Prime 27643329089459 ∧ ∀ H : ℕ, 27643329089459 ∣ H → SumOfRPowerful 3 (1167*H^3) :=
  ⟨pr27643329089459, certify 1167 1168 27643329089459 6 49737738166 21284220509 55239296684266 23606427338 (-1) 1 1 251319 323 (by decide +kernel)⟩
#print axioms multiple1167
theorem multiple1470 : Nat.Prime 295254741645169 ∧ ∀ H : ℕ, 295254741645169 ∣ H → SumOfRPowerful 3 (1470*H^3) :=
  ⟨pr295254741645169, certify 1470 1471 295254741645169 3 195789136849 406498352207 590107867267151 200307582703 (-1) 1 1 517679 528 (by decide +kernel)⟩
#print axioms multiple1470
theorem multiple1821 : Nat.Prime 326151712311419 ∧ ∀ H : ℕ, 326151712311419 ∣ H → SumOfRPowerful 3 (1821*H^3) :=
  ⟨pr326151712311419, certify 1821 1822 326151712311419 12 50094580894 487026226791 651945278482966 178712728597 (-1) 1 1 977821 805 (by decide +kernel)⟩
#print axioms multiple1821
theorem multiple1967 : Nat.Prime 815503969014863899 ∧ ∀ H : ℕ, 815503969014863899 ∣ H → SumOfRPowerful 3 (1967*H^3) :=
  ⟨pr815503969014863899, certify 1967 1966 815503969014863899 24 45100826400 165959361509 815918702284105084 414803539142765 (1) 1 1 2555301297 661 (by decide +kernel)⟩
#print axioms multiple1967
theorem multiple2039 : Nat.Prime 17574294184830405859 ∧ ∀ H : ℕ, 17574294184830405859 ∣ H → SumOfRPowerful 3 (2039*H^3) :=
  ⟨pr17574294184830405859, certify 2039 2038 17574294184830405859 96 2246380215466 1986262380533 17582916077798455822 8623302233654470 (1) 1 1 23724196595 5711 (by decide +kernel)⟩
#print axioms multiple2039

theorem all_gaps : ∀ m ∈ gaps3, ∃ p : ℕ, Nat.Prime p ∧ m < p ∧
    ∀ H : ℕ, p ∣ H → SumOfRPowerful 3 (m*H^3) := by
  intro m hm
  simp only [gaps3,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨571603, (multiple5).1, by decide, (multiple5).2⟩
  · exact ⟨24043, (multiple6).1, by decide, (multiple6).2⟩
  · exact ⟨50231, (multiple7).1, by decide, (multiple7).2⟩
  · exact ⟨1476031, (multiple12).1, by decide, (multiple12).2⟩
  · exact ⟨180281, (multiple13).1, by decide, (multiple13).2⟩
  · exact ⟨23708431, (multiple14).1, by decide, (multiple14).2⟩
  · exact ⟨482483, (multiple15).1, by decide, (multiple15).2⟩
  · exact ⟨142662539, (multiple20).1, by decide, (multiple20).2⟩
  · exact ⟨414311, (multiple21).1, by decide, (multiple21).2⟩
  · exact ⟨704999, (multiple22).1, by decide, (multiple22).2⟩
  · exact ⟨119617769, (multiple23).1, by decide, (multiple23).2⟩
  · exact ⟨21205043, (multiple31).1, by decide, (multiple31).2⟩
  · exact ⟨3218306263, (multiple38).1, by decide, (multiple38).2⟩
  · exact ⟨3597263, (multiple39).1, by decide, (multiple39).2⟩
  · exact ⟨10585639, (multiple46).1, by decide, (multiple46).2⟩
  · exact ⟨41403575287, (multiple47).1, by decide, (multiple47).2⟩
  · exact ⟨36585721103, (multiple53).1, by decide, (multiple53).2⟩
  · exact ⟨37673953, (multiple58).1, by decide, (multiple58).2⟩
  · exact ⟨376547401, (multiple69).1, by decide, (multiple69).2⟩
  · exact ⟨97586540339, (multiple77).1, by decide, (multiple77).2⟩
  · exact ⟨43653227, (multiple79).1, by decide, (multiple79).2⟩
  · exact ⟨304564327, (multiple85).1, by decide, (multiple85).2⟩
  · exact ⟨256530917449, (multiple95).1, by decide, (multiple95).2⟩
  · exact ⟨235658832011, (multiple101).1, by decide, (multiple101).2⟩
  · exact ⟨1027661207, (multiple103).1, by decide, (multiple103).2⟩
  · exact ⟨1285867763, (multiple111).1, by decide, (multiple111).2⟩
  · exact ⟨9494352619, (multiple175).1, by decide, (multiple175).2⟩
  · exact ⟨1971063973, (multiple196).1, by decide, (multiple196).2⟩
  · exact ⟨9666449884739, (multiple212).1, by decide, (multiple212).2⟩
  · exact ⟨122559184313, (multiple228).1, by decide, (multiple228).2⟩
  · exact ⟨27208261103, (multiple231).1, by decide, (multiple231).2⟩
  · exact ⟨14911091071, (multiple247).1, by decide, (multiple247).2⟩
  · exact ⟨133009850551, (multiple327).1, by decide, (multiple327).2⟩
  · exact ⟨2769840004229, (multiple444).1, by decide, (multiple444).2⟩
  · exact ⟨4739588610070999, (multiple458).1, by decide, (multiple458).2⟩
  · exact ⟨14221746307903, (multiple490).1, by decide, (multiple490).2⟩
  · exact ⟨428708252501, (multiple606).1, by decide, (multiple606).2⟩
  · exact ⟨27235218698856583, (multiple662).1, by decide, (multiple662).2⟩
  · exact ⟨46369537800574061, (multiple860).1, by decide, (multiple860).2⟩
  · exact ⟨7143109943083, (multiple975).1, by decide, (multiple975).2⟩
  · exact ⟨27643329089459, (multiple1167).1, by decide, (multiple1167).2⟩
  · exact ⟨295254741645169, (multiple1470).1, by decide, (multiple1470).2⟩
  · exact ⟨326151712311419, (multiple1821).1, by decide, (multiple1821).2⟩
  · exact ⟨815503969014863899, (multiple1967).1, by decide, (multiple1967).2⟩
  · exact ⟨17574294184830405859, (multiple2039).1, by decide, (multiple2039).2⟩
#print axioms all_gaps
end Erdos1107.Conic.Examples
