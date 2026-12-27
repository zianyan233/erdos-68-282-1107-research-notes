import NodeExact
import SharedWindow
import NormMoments

/-! 直接排除任何 D,C、节点与权的三至六阶同首根 Rule。 -/
namespace Erdos1107.Shared
open NodeFour Polynomial Erdos1107.Norm
noncomputable section

def total (r : ℕ) (s : List Node) : ℚ[X] :=
  (s.map (fun v => C (v.c:ℚ)*pencil (v.l:ℚ) (v.h:ℚ) r)).sum

lemma evaluator (r t : ℕ) (s : List Node) :
    eval (t:ℚ) (total r s)=((s.map (fun v => v.term r 1 t)).sum:ℕ) := by
  induction s with
  | nil => simp [total]
  | cons v s ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,eval_add,ih,Nat.cast_add]
    simp [pencil,Node.term]

lemma shape {r : ℕ} (c : Rule r) :
    C (c.D:ℚ)*(X+C 1)^(r+1)=C (c.D:ℚ)+X*total r c.rows := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono ?_
  rintro _ ⟨t,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_mul,eval_add,eval_pow,eval_C,eval_X,evaluator]
  have h := congrArg (fun x : ℕ => (x:ℚ)) (c.eqn 1 t)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,one_pow,mul_one] at h
  rwa [add_comm (t:ℚ) 1]

def samples (r : ℕ) (s : List Node) : List (ℚ×ℚ) :=
  s.map (fun v => ((v.h:ℚ)/v.l,(v.c:ℚ)*v.l^r))

lemma sample_coeff {r i : ℕ} (hi : i≤r) (s : List Node) (h : ∀ v ∈ s, 0<v.l) :
    (total r s).coeff i=seq (samples r s) i * (r.choose i:ℚ) := by
  induction s with
  | nil => simp [total,samples,seq]
  | cons v s ih =>
    have hp := h v (List.mem_cons_self ..)
    have hn : (v.l:ℚ)≠0 := by exact_mod_cast hp.ne'
    have ht := ih (fun _ hv => h _ (List.mem_cons_of_mem _ hv))
    have ha : (v.h:ℚ)^i*v.l^(r-i)=(v.l:ℚ)^r*((v.h:ℚ)/v.l)^i := by
      rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero i hn),mul_assoc,←pow_add,
        Nat.sub_add_cancel hi,mul_comm]
    unfold total samples at *
    simp only [List.map_cons,List.sum_cons,coeff_add,coeff_C_mul,pencil_coeff _ _ hi,
      ha,ht,seq]
    ring

lemma recover {r : ℕ} (c : Rule r) (j : ℕ) (hj : j≤r) :
    seq (reweight (samples r c.rows) (1/((c.D:ℚ)*(r+1)))) j=1/((j:ℚ)+1) := by
  have h := congrArg (fun p : ℚ[X] => p.coeff (j+1)) (shape c)
  simp only [coeff_add,coeff_C_mul,coeff_X_add_C_pow,one_pow,one_mul,
    coeff_C, Nat.succ_ne_zero, ite_false,zero_add,coeff_X_mul] at h
  rw [sample_coeff hj _ (fun v hv => (c.valid v hv).1)] at h
  have hD : (c.D:ℚ)≠0 := by exact_mod_cast c.pd.ne'
  have hR : (r:ℚ)+1≠0 := by positivity
  have hJ : (j:ℚ)+1≠0 := by positivity
  have hB : (r.choose j:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hc : ((r:ℚ)+1)*(r.choose j:ℚ)=((r+1).choose (j+1):ℚ)*((j:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq r j
  rw [multiply,one_div,inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hD hR)]
  apply mul_right_cancel₀ hB
  rw [←h,show (c.D:ℚ)*(r+1)*(1/((j:ℚ)+1))*(r.choose j:ℚ)=
      (c.D:ℚ)*(((r:ℚ)+1)*(r.choose j:ℚ))/((j:ℚ)+1) by ring,
    hc,←mul_assoc,mul_div_cancel_right₀ _ hJ]

theorem unavailable {r : ℕ} (hr : 3≤r) (hu : r≤6) : IsEmpty (Rule r) := by
  refine ⟨fun c => impossible hr hu _ ?_ (recover c)⟩
  simpa only [reweight,samples,List.length_map] using c.length

#print axioms shape
#print axioms sample_coeff
#print axioms recover
#print axioms unavailable
end
end Erdos1107.Shared
