import PeakFlat.ClockPathBlocks

/-! Clipping a path phase costs at most the sum of the per-tick
errors, uniformly in the path. Independent copies add their errors
linearly rather than exponentially. -/
noncomputable section
namespace PeakFlat.ClockPathClipping
open Finset
open PeakFlat.FiniteClockPaths
variable {S E : Type*}

theorem norm_mul_sub_mul_le {a b c d : ℂ} (ha : ‖a‖≤1) (hd : ‖d‖≤1) :
    ‖a*b-c*d‖≤‖a-c‖+‖b-d‖ := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
    (mul_le_of_le_one_right (norm_nonneg _) hd) |>.trans_eq (add_comm _ _)

theorem norm_pathProduct_sub_pathProduct_le (next : S→E→S) (L M : ℕ→S→E→ℂ)
    (hL : ∀ t s e,‖L t s e‖=1) (hM : ∀ t s e,‖M t s e‖=1)
    (ε : ℕ→ℝ) (hε : ∀ t s e,‖L t s e-M t s e‖≤ε t)
    (t n : ℕ) (s : S) (w : Fin n→E) :
    ‖pathProduct next L t n s w-pathProduct next M t n s w‖≤∑ j∈range n,ε (t+j) := by
  induction n generalizing t s with
  | zero => simp only [pathProduct,sub_self,norm_zero,range_zero,sum_empty,le_refl]
  | succ n ih =>
    simp only [pathProduct]
    have H := norm_mul_sub_mul_le (b:=pathProduct next L (t+1) n (next s (w 0)) (fun i=>w i.succ))
      (c:=M t s (w 0)) (hL t s (w 0)).le
      (pathProduct_norm_one next M hM (t+1) n (next s (w 0)) (fun i=>w i.succ)).le
    refine H.trans ((add_le_add (hε t s (w 0)) (ih _ _ _)).trans_eq ?_)
    rw [sum_range_succ']
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    rw [add_comm]

theorem norm_finset_prod_sub_prod_le {J : Type*} (B : Finset J) (x y : J→ℂ)
    (hx : ∀ j∈B,‖x j‖≤1) (hy : ∀ j∈B,‖y j‖≤1) :
    ‖(∏ j∈B,x j)-(∏ j∈B,y j)‖≤∑ j∈B,‖x j-y j‖ := by
  classical
  induction B using Finset.induction_on with
  | empty => simp only [prod_empty,sub_self,norm_zero,sum_empty,le_refl]
  | insert j B hj ih =>
    rw [prod_insert hj,prod_insert hj,sum_insert hj]
    have H : ‖∏ k∈B,y k‖≤1 := by
      rw [norm_prod,←Finset.prod_const_one (s:=B)]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun k hk=>hy k (mem_insert_of_mem hk))
    exact (norm_mul_sub_mul_le (hx j (mem_insert_self ..)) H).trans
      (add_le_add_right (ih (fun k hk=>hx k (mem_insert_of_mem hk)) (fun k hk=>hy k (mem_insert_of_mem hk))) _)

#print axioms norm_pathProduct_sub_pathProduct_le
#print axioms norm_finset_prod_sub_prod_le
end PeakFlat.ClockPathClipping
