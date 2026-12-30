module

public import PricePlane.Layers

/-!
# The two local factorizations

The old letter is h, the new letter is i. The upper route creates i
before summing over h. The lower route sums over h first. In both
routes an individual creation or contraction stage has squared norm
at most the alphabet size. These statements hold on arbitrary vectors
in the old letter times the auxiliary register.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

variable {I : Type*} [LinearOrder I] [Fintype I]

def emit (k : ℕ) (v : Wedge I k) (i : I) : Wedge I (k+1) := raiseOp k i v

def collect (k : ℕ) (v : I → Wedge I (k+1)) : Wedge I k := ∑ h, lowerOp k h (v h)

theorem emit_bound (k : ℕ) (v : Wedge I k) :
    ∑ i, ‖emit k v i‖ ^ 2 ≤ Fintype.card I * ‖v‖ ^ 2 := by
  simpa only [Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
    (fun i => ‖emit k v i‖ ^ 2) _ (fun i _ => raise_bound k i v)

theorem collect_bound (k : ℕ) (v : I → Wedge I (k+1)) :
    ‖collect k v‖ ^ 2 ≤ Fintype.card I * ∑ h, ‖v h‖ ^ 2 :=
  (square_sum_bound _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun h _ => lower_bound k h (v h)) (Nat.cast_nonneg _))

def upperRoute (k : ℕ) (v : I → Wedge I (k+1)) (i : I) : Wedge I (k+1) :=
  collect (k+1) (fun h => emit (k+1) (v h) i)

def lowerRoute (k : ℕ) (v : I → Wedge I (k+1)) : I → Wedge I (k+1) :=
  emit k (collect k v)

/-- The identity includes arbitrary correlations with the starting
exterior register. In particular one may substitute each EPR column. -/
theorem routes_sum (k : ℕ) (v : I → Wedge I (k+1)) :
    upperRoute k v + lowerRoute k v = v := by
  funext i
  rw [Pi.add_apply,upperRoute,lowerRoute,emit,collect,collect,map_sum,
    ← Finset.sum_add_distrib]
  simp only [emit,split_apply]
  exact Fintype.sum_ite_eq' i v

theorem upperRoute_bound (k : ℕ) (v : I → Wedge I (k+1)) :
    ∑ i, ‖upperRoute k v i‖ ^ 2 ≤ (Fintype.card I : ℝ)^2 * ∑ h, ‖v h‖ ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun i _ =>
    collect_bound (k+1) (fun h => emit (k+1) (v h) i)) ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => emit_bound (k+1) (v h)

theorem lowerRoute_bound (k : ℕ) (v : I → Wedge I (k+1)) :
    ∑ i, ‖lowerRoute k v i‖ ^ 2 ≤ (Fintype.card I : ℝ)^2 * ∑ h, ‖v h‖ ^ 2 := by
  rw [sq,mul_assoc]
  exact (emit_bound k _).trans
    (mul_le_mul_of_nonneg_left (collect_bound k v) (Nat.cast_nonneg _))

end PhasePrices.Plane
