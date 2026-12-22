import CutOverlaps.PairNormalMaps

/-! The genuine dictionary on L/T has exactly the same product cells
as the ambient dictionary on E/(T + Lᗮ), at every length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}


def restrictedLetter (l : invariant s L) (into : ∀ i, c i ∈ L) (a : A) :
    Function.End (↥L) := fun x =>
  ⟨c a + (s a).ratio • (s a).unitaryPart x.val,
    L.add_mem (into a) (L.smul_mem _ (l a x.val x.property))⟩

def restricted (l : invariant s L) (into : ∀ i, c i ∈ L) (T : Plane K) (a : A) :
    Function.End ((↥L) ⧸ (T.comap L.subtype)) := fun q =>
  (T.comap L.subtype).mkQ (restrictedLetter l into a
    ((T.comap L.subtype).mkQ_surjective q).choose)

theorem restrictedLetter_eq (l : invariant s L) (into : ∀ i, c i ∈ L) (a : A) (x : L) :
    (restrictedLetter l into a x).val = Affine.letter (RatioMark.linear s) c a x.val := by
  change c a + (s a).ratio • (s a).unitaryPart x.val = c a + (s a).act x.val
  rw [RatioMark.act_unitary]

theorem restricted_coset (T : Plane K) (x y : L) :
    (T.comap L.subtype).mkQ x = (T.comap L.subtype).mkQ y ↔
      perpendicular T x.val = perpendicular T y.val := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    ←sub_eq_zero,←map_sub,kernel]
  rfl

theorem restricted_step (l : invariant s L) (into : ∀ i, c i ∈ L) (t : invariant s T)
    (a : A) (x : L) :
    restricted l into T a ((T.comap L.subtype).mkQ x) =
      (T.comap L.subtype).mkQ (restrictedLetter l into a x) := by
  rw [restricted,restricted_coset,restrictedLetter_eq,restrictedLetter_eq,affine_map t,
    affine_map t,(restricted_coset T _ x).mp
      ((T.comap L.subtype).mkQ_surjective ((T.comap L.subtype).mkQ x)).choose_spec]

theorem restricted_product (l : invariant s L) (into : ∀ i, c i ∈ L) (t : invariant s T)
    (n : ℕ) (w : Path A) (x : L) :
    multiply (restricted l into T) n w ((T.comap L.subtype).mkQ x) =
      (T.comap L.subtype).mkQ
        ⟨multiply (Affine.letter (RatioMark.linear s) c) n w x.val,
          affine_mem l into n w x.property⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change multiply (restricted l into T) n w
      (restricted l into T (w n) ((T.comap L.subtype).mkQ x)) = _
    rw [restricted_step l into t,ih]
    congr 1
    apply Subtype.ext
    exact congrArg (fun z => multiply (Affine.letter (RatioMark.linear s) c) n w z)
      (restrictedLetter_eq l into (w n) x)


end CutOverlaps.Dictionary.MetricCode
