import PeakFlat.FiniteClockPaths

/-! Concatenating arbitrary finite clock paths factors both their
weights and their signed phase products at the true middle state.
The nested finite sums range over every possible path, not selected
representative histories. -/
noncomputable section
namespace PeakFlat.ClockPathBlocks
open Finset
open PeakFlat.FiniteClockPaths
variable {S E : Type*}

def join {m : ℕ} (v : Fin m→E) : (n : ℕ)→(Fin n→E)→(Fin (m+n)→E)
  | 0,_ => v
  | n+1,w => Fin.cons (w 0) (join v n (fun i=>w i.succ))

theorem pathEnd_join (next : S→E→S) {n m : ℕ} (s : S)
    (w : Fin n→E) (v : Fin m→E) :
    pathEnd next (m+n) s (join v n w)=pathEnd next m (pathEnd next n s w) v := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [join,pathEnd,Nat.add_succ,Fin.cons_zero,Fin.cons_succ]
    exact ih _ _

theorem pathProduct_join {M : Type*} [Monoid M] (next : S→E→S) (L : ℕ→S→E→M)
    {n m : ℕ} (t : ℕ) (s : S) (w : Fin n→E) (v : Fin m→E) :
    pathProduct next L t (m+n) s (join v n w)=
      pathProduct next L t n s w*pathProduct next L (t+n) m (pathEnd next n s w) v := by
  induction n generalizing t s with
  | zero => simp only [join,pathProduct,one_mul,Nat.add_zero,pathEnd]
  | succ n ih =>
    change L t s (w 0)*pathProduct next L (t+1) (m+n) (next s (w 0)) (join v n (fun i=>w i.succ)) =
      (L t s (w 0)*pathProduct next L (t+1) n (next s (w 0)) (fun i=>w i.succ))*
        pathProduct next L (t+(n+1)) m (pathEnd next n (next s (w 0)) (fun i=>w i.succ)) v
    rw [ih,show t+1+n=t+(n+1) by omega,mul_assoc]

theorem pathProduct_static_time {M : Type*} [Monoid M] (next : S→E→S) (L : S→E→M)
    (t n : ℕ) (s : S) (w : Fin n→E) :
    pathProduct next (fun _=>L) t n s w=pathProduct next (fun _=>L) 0 n s w := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [pathProduct]
    exact congrArg (L s (w 0)*·) ((ih _ _ _).trans (ih _ _ _).symm)

theorem weight_join (p : S→E→ℝ) (next : S→E→S) {n m : ℕ} (s : S)
    (w : Fin n→E) (v : Fin m→E) :
    weight p next (m+n) s (join v n w)=
      weight p next n s w*weight p next m (pathEnd next n s w) v := by
  unfold weight
  rw [pathProduct_join,pathProduct_static_time (t:=0+n)]

variable [Fintype E]
theorem path_sum_join {M : Type*} [AddCommMonoid M] (n m : ℕ) (F : (Fin (m+n)→E)→M) :
    (∑ w,F w)=∑ u : Fin n→E,∑ v : Fin m→E,F (join v n u) := by
  induction n with
  | zero => simp only [join,Nat.add_zero,Fintype.sum_unique]
  | succ n ih =>
    change (∑ w : Fin ((m+n)+1)→E,F w)=∑ u : Fin (n+1)→E,∑ v : Fin m→E,F (join v (n+1) u)
    rw [path_sum_head (m+n) F,path_sum_head n]
    refine Finset.sum_congr rfl (fun e _=>?_ )
    rw [ih (fun w=>F (Fin.cons e w))]
    simp only [join,Fin.cons_zero,Fin.cons_succ]

#print axioms pathProduct_join
#print axioms path_sum_join
end PeakFlat.ClockPathBlocks
