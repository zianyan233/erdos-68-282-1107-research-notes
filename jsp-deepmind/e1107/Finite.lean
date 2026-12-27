import Bitset
namespace Erdos1107
open Nat

def table3 : List ℕ :=
 [0,1,8,16,27,32,64,81,125,128,216,243,256,343,432,512,625,648,729,864,1000,1024,
  1296,1331,1728,1944,2000,2048,2187,2197,2401,2592,2744,3125,3375,3456,3888,4000,
  4096,4913,5000,5184,5488,5832,6561,6859,6912,7776,8000,8192,9261,10000]

def gaps3 : List ℕ :=
 [5,6,7,12,13,14,15,20,21,22,23,31,38,39,46,47,53,58,69,77,79,85,95,101,103,111,
  175,196,212,228,231,247,327,444,458,490,606,662,860,975,1167,1470,1821,1967,2039]

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

lemma table3_complete : ∀ n ≤ 10000, Full 3 n → n ∈ table3 := by
  refine complete_table (ps:=[2,3,5,7,11,13,17,19]) (P:=22) (by decide) (by decide)
    (by decide) ?_ ?_
  · decide +kernel
  · decide +kernel

def cert3 : List (ℕ × ℕ × ℕ) :=
 [(0, 1, 1),(1, 1, 1),(2, 1, 1),(1, 2, 1),(3, 1, 1),(1, 1, 2),
  (4, 1, 1),(1, 3, 1),(5, 1, 1),(2, 2, 1),(6, 1, 1),(1, 1, 3),
  (1, 4, 1),(7, 1, 1),(3, 2, 1),(1, 2, 2),(1, 5, 1),(2, 3, 1),
  (9, 1, 1),(3, 1, 2),(10, 1, 1),(1, 1, 4),(1, 6, 1),(11, 1, 1),
  (12, 1, 1),(2, 1, 3),(5, 2, 1),(2, 4, 1),(3, 3, 1),(13, 1, 1),
  (1, 7, 1),(1, 3, 2),(14, 1, 1),(1, 1, 5),(15, 1, 1),(6, 2, 1),
  (1, 2, 3),(5, 1, 2),(1, 8, 1),(17, 1, 1),(2, 5, 1),(4, 3, 1),
  (7, 2, 1),(18, 1, 1),(1, 9, 1),(19, 1, 1),(3, 4, 1),(1, 1, 6),
  (20, 1, 1),(1, 4, 2),(21, 1, 1),(1, 10, 1)]

def fullValue (t : ℕ × ℕ × ℕ) := t.1^3*t.2.1^4*t.2.2^5

lemma table3_sound : ∀ n ∈ table3, Full 3 n := by
  have eq : table3 = cert3.map fullValue := by decide +kernel
  rw [eq]
  intro n hn
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hn
  exact full_mul (full_mul (full_pow t.1 3)
    (full_of_le_full 3 _ (by decide : 3 ≤ 4) (full_pow t.2.1 4)))
    (full_of_le_full 3 _ (by decide : 3 ≤ 5) (full_pow t.2.2 5))

lemma table_bits :
   ((layers table3 4 ^^^ shiftUnion 1 gaps3) &&& (2^(10000+1)-1)) = 2^(10000+1)-1 ∧
   ((layers table3 4 &&& shiftUnion 1 gaps3) &&& (2^(10000+1)-1)) = 0 := by
  decide +kernel

lemma bitset_exact {xs gaps : List ℕ} {N n : ℕ}
    (hb : ((layers xs 4 ^^^ shiftUnion 1 gaps) &&& (2^(N+1)-1)) = 2^(N+1)-1)
    (hn : n ≤ N) : (layers xs 4).testBit n=true ↔ n ∉ gaps := by
  have h := congrArg (fun z : ℕ => z.testBit n) hb
  have hi : n < N+1 := by omega
  simp only [testBit_and,testBit_xor,testBit_two_pow_sub_one,decide_eq_true hi,
      Bool.and_true] at h
  have he : (shiftUnion 1 gaps).testBit n = true ↔ n ∈ gaps := by
    rw [shift_mem]
    simp only [show (1:ℕ)=2^0 by decide, testBit_two_pow,decide_eq_true_eq]
    simp
  rw [show n ∉ gaps ↔ ¬ (shiftUnion 1 gaps).testBit n = true from not_congr he.symm]
  cases h1 : (layers xs 4).testBit n <;> cases h2 : (shiftUnion 1 gaps).testBit n <;>
    simp_all

theorem exact_10000 (n : ℕ) (hn : n ≤ 10000) :
    SumOfRPowerful 3 n ↔ n ∉ gaps3 := by
  rw [← four_bit_iff table3_sound (fun x hx => table3_complete x (hx.trans hn))]
  exact bitset_exact (N:=10000) (xs:=table3) (gaps:=gaps3) table_bits.1 hn

theorem last_local_miss : ¬ SumOfRPowerful 3 2039 ∧
   ∀ n, 2040 ≤ n → n ≤ 10000 → SumOfRPowerful 3 n := by
  constructor
  · rw [exact_10000 _ (by decide)]
    decide
  · intro n h1 h2
    rw [exact_10000 _ h2]
    have hc : ∀ x ∈ gaps3, x < 2040 := by decide
    exact fun h => (hc n h).not_ge h1

lemma no_small_bits :
   (shiftUnion (layers table3 3) (table3.filter (· < 343))).testBit 9823 = false := by
  decide +kernel

theorem minimum_9823 : Four 9823 343 1024 3456 5000 ∧
  ∀ x y z w, Four 9823 x y z w → 343 ≤ x := by
  constructor
  · exact ⟨table3_sound _ (by decide),table3_sound _ (by decide),
      table3_sound _ (by decide),table3_sound _ (by decide),by decide⟩
  · intro x y z w h
    obtain ⟨hx,hy,hz,hw,e⟩ := h
    by_contra! hsmall
    have h3 : (layers table3 3).testBit (y+z+w) = true := by
      apply (layers_spec _ _ _).mpr
      refine ⟨[y,z,w],rfl,?_,by simp [add_assoc]⟩
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl <;> apply table3_complete <;> omega
    have he : x ∈ table3.filter (· < 343) :=
      List.mem_filter.mpr ⟨table3_complete x (by omega) hx,decide_eq_true hsmall⟩
    have hm := (shift_mem _ 9823 _).mpr ⟨x,he,y+z+w,h3,by omega⟩
    rw [no_small_bits] at hm
    contradiction
#print axioms exact_10000
#print axioms last_local_miss
#print axioms minimum_9823
end Erdos1107
