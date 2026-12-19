import PeakFlat.LabeledPhaseTransfer
import PeakFlat.PositiveBlockTests

/-! Genuine finite paths of the labeled chain. A word's weight
and phase factor use the correct state after every previous tick. -/
noncomputable section
namespace PeakFlat.FiniteClockPaths
open Finset
open PeakFlat.LabeledPhaseTransfer PeakFlat.PositiveBlockTests
variable {S E : Type*}

def pathEnd (next : S→E→S) : (n : ℕ) → S → (Fin n→E) → S
  | 0,s,_ => s
  | n+1,s,w => pathEnd next n (next s (w 0)) (fun i=>w i.succ)

def pathProduct {P : Type*} [Monoid P] (next : S→E→S) (L : ℕ→S→E→P) :
    ℕ → (n : ℕ) → S → (Fin n→E) → P
  | _,0,_,_ => 1
  | t,n+1,s,w => L t s (w 0)*pathProduct next L (t+1) n (next s (w 0)) (fun i=>w i.succ)

def weight (p : S→E→ℝ) (next : S→E→S) (n : ℕ) (s : S) (w : Fin n→E) :=
  pathProduct next (fun _=>p) 0 n s w

private theorem weight_independent_start (p : S→E→ℝ) (next : S→E→S)
    (t n : ℕ) (s : S) (w : Fin n→E) : pathProduct next (fun _=>p) t n s w=weight p next n s w := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    unfold weight
    simp only [pathProduct]
    congr 1
    exact (ih _ _ _).trans (ih _ _ _).symm

theorem weight_cons (p : S→E→ℝ) (next : S→E→S) (n : ℕ) (s : S)
    (e : E) (w : Fin n→E) :
    weight p next (n+1) s (Fin.cons e w)=p s e*weight p next n (next s e) w := by
  unfold weight
  rw [pathProduct,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [weight_independent_start]
  rfl

theorem weight_nonneg (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e)
    (n : ℕ) (s : S) (w : Fin n→E) : 0≤weight p next n s w := by
  induction n generalizing s with
  | zero => simp only [weight,pathProduct,zero_le_one]
  | succ n ih =>
    unfold weight
    rw [pathProduct,weight_independent_start]
    exact mul_nonneg (hp _ _) (ih _ _)

theorem pathProduct_norm_one (next : S→E→S) (L : ℕ→S→E→ℂ) (hL : ∀ t s e,‖L t s e‖=1)
    (t n : ℕ) (s : S) (w : Fin n→E) : ‖pathProduct next L t n s w‖=1 := by
  induction n generalizing t s with
  | zero => simp only [pathProduct,norm_one]
  | succ n ih => simp only [pathProduct,norm_mul,hL,ih,mul_one]

variable [Fintype E]

theorem path_sum_head {T : Type*} [AddCommMonoid T] (n : ℕ) (F : (Fin (n+1)→E)→T) :
    (∑ w,F w)=∑ e,∑ w : Fin n→E,F (Fin.cons e w) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>E)
  have H := e.sum_comp F
  change (∑ w : E×(Fin n→E),F (Fin.cons w.1 w.2))=∑ w,F w at H
  rw [Fintype.sum_prod_type] at H
  exact H.symm

theorem weight_sum_one (p : S→E→ℝ) (next : S→E→S) (hm : ∀ s,∑ e,p s e=1)
    (n : ℕ) (s : S) : ∑ w : Fin n→E,weight p next n s w=1 := by
  classical
  induction n generalizing s with
  | zero => simp only [weight,pathProduct,Fintype.sum_unique]
  | succ n ih =>
    rw [path_sum_head]
    unfold weight
    simp only [pathProduct,Fin.cons_zero,Fin.cons_succ,weight_independent_start,←Finset.mul_sum,ih,mul_one,hm]

theorem complex_path_transfer [Fintype S] (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (L : ℕ→S→E→ℂ) (hL : ∀ t s e,‖L t s e‖≤1) (t n : ℕ) (v : S→ℂ) (s : S) :
    products (fun i=>step p next (L i) hp hm zero_le_one (hL i)) t n v s =
      ∑ w : Fin n→E,(weight p next n s w:ℂ)*pathProduct next L t n s w*v (pathEnd next n s w) := by
  classical
  induction n generalizing t s with
  | zero => simp only [products,ContinuousLinearMap.id_apply,weight,pathProduct,pathEnd,
      Complex.ofReal_one,one_mul,Fintype.sum_unique]
  | succ n ih =>
    rw [path_sum_head]
    change (∑ e,(p s e:ℂ)*L t s e*
      products (fun i=>step p next (L i) hp hm zero_le_one (hL i)) (t+1) n v (next s e))=_
    apply Finset.sum_congr rfl
    intro e _
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _=>?_ )
    simp only [pathProduct,pathEnd,weight_cons,Fin.cons_zero,Fin.cons_succ,
      Complex.ofReal_mul]
    ring

theorem real_path_transfer (p : S→E→ℝ) (next : S→E→S)
    (L : ℕ→S→E→ℝ) (t n : ℕ) (s : S) :
    testExpectation (fun _=>p) (fun _=>next) L t n s =
      ∑ w : Fin n→E,weight p next n s w*pathProduct next L t n s w := by
  classical
  induction n generalizing t s with
  | zero => simp only [testExpectation,weight,pathProduct,mul_one,Fintype.sum_unique]
  | succ n ih =>
    rw [path_sum_head,testExpectation]
    apply Finset.sum_congr rfl
    intro e _
    rw [ih,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _=>?_ )
    simp only [pathProduct,weight_cons,Fin.cons_zero,Fin.cons_succ]
    ring

omit [Fintype E] in
theorem pathProduct_pointwise_prod {M : Type*} [CommMonoid M] {J : Type*} [Fintype J]
    (next : S→E→S) (L : J→ℕ→S→E→M) (t n : ℕ) (s : S) (w : Fin n→E) :
    pathProduct next (fun i x e=>∏ j,L j i x e) t n s w=∏ j,pathProduct next (L j) t n s w := by
  induction n generalizing t s with
  | zero => simp only [pathProduct,prod_const_one]
  | succ n ih => simp only [pathProduct,ih,Finset.prod_mul_distrib]

#print axioms complex_path_transfer
#print axioms real_path_transfer
#print axioms pathProduct_pointwise_prod
end PeakFlat.FiniteClockPaths
