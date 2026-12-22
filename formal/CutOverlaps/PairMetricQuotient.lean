import CutOverlaps.PairMetricNested

/-! Dictionary cells on the algebraic quotient E/V. A product
is determined there by its values on cosets. Retaining its action
on the discarded directions costs at most the linear marker. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {V : Plane K}

def induced (s : A → RatioMark K) (c : A → Space K) (V : Plane K) (i : A) :
    Function.End (Space K ⧸ V) :=
  fun u => V.mkQ (Affine.letter (RatioMark.linear s) c i (V.mkQ_surjective u).choose)

theorem kernel (V : Plane K) (x : Space K) : perpendicular V x = 0 ↔ x ∈ V := by
  refine ⟨fun h => ?_,kills V⟩
  have e := split_plane V x
  rw [h,zero_add] at e
  exact e ▸ V.starProjection_apply_mem x

theorem coset (V : Plane K) (x y : Space K) :
    V.mkQ x = V.mkQ y ↔ perpendicular V x = perpendicular V y := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    ←sub_eq_zero,←map_sub,kernel]

theorem induced_step (inv : invariant s V) (i : A) (x : Space K) :
    induced s c V i (V.mkQ x) = V.mkQ (Affine.letter (RatioMark.linear s) c i x) := by
  rw [induced,coset,affine_map inv,affine_map inv,
    (coset V _ x).mp (V.mkQ_surjective (V.mkQ x)).choose_spec]

theorem induced_product (inv : invariant s V) (n : ℕ) (v : Path A) (x : Space K) :
    multiply (induced s c V) n v (V.mkQ x) =
      V.mkQ (multiply (Affine.letter (RatioMark.linear s) c) n v x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change multiply (induced s c V) n v (induced s c V (v n) (V.mkQ x)) = _
    rw [induced_step inv,ih]
    rfl

theorem quotient_eq (inv : invariant s V) (n : ℕ) (v w : Path A) :
    multiply (induced s c V) n v = multiply (induced s c V) n w ↔
    ∀ x, perpendicular V (multiply (Affine.letter (RatioMark.linear s) c) n v x) =
      perpendicular V (multiply (Affine.letter (RatioMark.linear s) c) n w x) := by
  constructor
  · intro e x
    rw [←coset,←induced_product inv,←induced_product inv,e]
  intro eq
  funext u
  obtain ⟨x,rfl⟩ := V.mkQ_surjective u
  rw [induced_product inv,induced_product inv,coset]
  exact eq x

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem quotient_cells (inv : invariant s V) (n : ℕ) :
    (productLabel (Affine.letter (RatioMark.linear s) (offsets c V)) n).refines
      (productLabel (induced s c V) n) := by
  intro v w h
  have e := (product_eq _ _ _ _).mp h
  apply (product_eq _ _ _ _).mpr
  rw [quotient_eq inv]
  intro x
  rw [affine_prefix inv,affine_prefix inv,e]

theorem marked_cells (inv : invariant s V) (n : ℕ) :
    ((productLabel (induced s c V) n).pair (productLabel s n)).refines
      (productLabel (Affine.letter (RatioMark.linear s) (offsets c V)) n) := by
  intro v w h
  have same := (quotient_eq inv n w v).mp ((product_eq _ _ _ _).mp h.1) 0
  rw [affine_prefix inv,affine_prefix inv,map_zero] at same
  have linear := (product_eq _ _ _ _).mp h.2
  apply (product_eq _ _ _ _).mpr
  funext x
  rw [Affine.action,Affine.action,←RatioMark.act_word,←RatioMark.act_word,linear]
  exact congrArg (· + _) same


end CutOverlaps.Dictionary.MetricCode
