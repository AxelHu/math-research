import CutOverlaps.PairQuotientScalar

/-! Restricting the quotient to the normalized interval preserves
every product cell. The empty word acts on both ambient spaces by
the identity. Positive words factor through the surviving line. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

open TestGeometry
variable (u : Axis (Fin 2)) (view : ∀ x, perpendicular V x = ⟪u.val,x⟫ • u.val)

include view in
theorem quotient_word (n : ℕ) (w : Path A) (x : Space (Fin 2)) :
    multiply (q.quotient V) (n+1) w x =
      liftScalar u (composeMaps (q.line u) (n+1) w (scalar u x)) := by
  induction n generalizing x with
  | zero => exact q.quotient_step u view _ x
  | succ n ih =>
    change multiply (q.quotient V) (n+1) w (q.quotient V (w (n+1)) x) = _
    rw [ih,q.quotient_step u view,scalar_lift]
    rfl

/-- An affine product is determined by its values at the two endpoints. -/
theorem interpolate (n : ℕ) (w : Path A) (x : ℝ) :
    composeMaps (q.line u) n w x =
      (1-x) * composeMaps (q.line u) n w 0 + x * composeMaps (q.line u) n w 1 := by
  induction n generalizing x with
  | zero => simp [composeMaps]
  | succ n ih =>
    simp only [composeMaps,Function.comp_apply]
    rw [ih (q.line u (w n) x),ih (q.line u (w n) 0),ih (q.line u (w n) 1)]
    unfold line
    ring

include view in
theorem quotient_products (n : ℕ) (v w : Path A) :
    multiply (q.quotient V) n v = multiply (q.quotient V) n w ↔
      EqOn (composeMaps (q.line u) n v) (composeMaps (q.line u) n w) Line.segment := by
  cases n with
  | zero => exact ⟨fun _ _ _ => rfl,fun _ => rfl⟩
  | succ n =>
    constructor
    · intro same t _
      have eq := congrArg (scalar u) (congrFun same (liftScalar u t))
      rw [q.quotient_word u view,q.quotient_word u view,scalar_lift,scalar_lift,scalar_lift] at eq
      exact eq
    intro same
    funext x
    rw [q.quotient_word u view,q.quotient_word u view,
      q.interpolate u _ v _,q.interpolate u _ w _,same Line.origin,same Line.endpoint]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include view in
theorem quotient_labels :
    productLabel (q.quotient V) = originalLabel (q.line u) Line.segment := by
  funext n
  apply Cells.ext
  intro w
  ext v
  rw [product_eq,q.quotient_products u view]
  change _ ↔ (fun z : Line.segment => composeMaps (q.line u) n (extend (block 0 n v)) z) =
    fun z : Line.segment => composeMaps (q.line u) n (extend (block 0 n w)) z
  rw [maps_agree _ n (read_extend _),maps_agree _ n (read_extend _)]
  exact ⟨fun eq => funext fun z => eq z.property,fun eq x hx => congrFun eq ⟨x,hx⟩⟩

include view in
theorem quotient_rate : Tendsto (fun n : ℕ => entropyOf p
    (originalLabel (q.line u) Line.segment n) / n) atTop (𝓝 (q.quotientRate p V)) := by
  rw [←q.quotient_labels u view]
  exact rate_limit _ _

end CutOverlaps.History.Sim.Frame