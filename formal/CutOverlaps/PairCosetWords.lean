import CutOverlaps.PairMetricSimilarity

/-! A finite-state description of products with commuting increments.
It applies in particular to finite extensions of abelian groups,
including reversing maps in two dimensions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

open Finset

variable {A M F Z : Type*} [Monoid M] [CommMonoid Z] {f : A → M}


structure CommutingSteps (f : A → M) (F Z : Type*) [CommMonoid Z] where
  start : F
  step : F → A → F
  emit : F × A → Z
  eval : Z → F → M
  init : eval 1 start = 1
  update : ∀ z i a, eval z i * f a = eval (z * emit (i,a)) (step i a)

namespace CommutingSteps
variable (q : CommutingSteps f F Z)

def state : ℕ → Path A → F
  | 0, _ => q.start
  | n+1, w => q.step (state n w) (w n)

def marks (w : Path A) : Path (F × A) := fun j => (q.state j.toNat w,w j)

theorem product (n : ℕ) (w : Path A) :
    multiply f n w =
      q.eval (∏ j ∈ range n, q.emit (q.marks w j)) (q.state n w) := by
  induction n with
  | zero => rw [range_zero,Finset.prod_empty,state,q.init]; rfl
  | succ n ih =>
    rw [multiply,ih,q.update,prod_range_succ,state]
    simp only [marks,Int.toNat_natCast]

variable [Fintype F] [Fintype A]

def decode (n : ℕ) (key : F × (F × A → Fin (n+1))) : M :=
  q.eval (∏ x, q.emit x ^ (key.2 x).val) key.1

theorem decode_word (n : ℕ) (w : Path A) :
    multiply f n w = q.decode n (q.state n w, Similarity.tally n (q.marks w)) := by
  rw [q.product,decode]
  have maps (j : ℕ) (_ : j ∈ range n) : q.marks w j ∈ Finset.univ := mem_univ _
  rw [←prod_fiberwise_of_maps_to maps]
  apply congrArg (fun r => q.eval r (q.state n w))
  refine prod_congr rfl ?_
  intro a _
  refine Eq.trans (b := ∏ _ ∈ (range n).filter (fun j : ℕ => q.marks w j = a),
      q.emit a) ?_ ?_
  · exact prod_congr rfl fun i hi => congrArg q.emit (mem_filter.mp hi).2
  rw [prod_const]
  dsimp only [Similarity.tally]
  congr 3

end CommutingSteps

end CutOverlaps.Dictionary.MetricCode
