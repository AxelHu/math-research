import CutOverlaps.SamePosterior

/-! A finite stationary observation at zero. Only a finite past,
a bounded auxiliary label and a finite future word occur here. The
auxiliary label may depend on the whole path. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.StationaryCut
open Transfer Packet

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K]
    (p : Process A) (s : A → RatioMark K) (c : A → Space K)


abbrev Sample (A K : Type*) (i R : ℕ) := (Word A i × (K → Fin 7)) × Word A R

variable (i R : ℕ) (L : Path A → K → Fin 7)

def record (x : Path A) : Sample A K i R :=
  ((block 0 i (MobiusOverlaps.Cuts.shift (-(i:ℤ)) x),L x),block 0 R x)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K] in
theorem recorded (h : Measurable L) : Measurable (record i R L) :=
  (((measurable_block 0 i).comp (measurable_shift (-(i:ℤ)))).prodMk h).prodMk (measurable_block _ _)

def law := p.law.map (record i R L)

variable (hL : Measurable L)
include hL in
omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Fintype K] in
theorem preserves : MeasurePreserving (record i R L) p.law (law p i R L) :=
  ⟨recorded _ _ _ hL,rfl⟩

def observation (w : Sample A K i R) := Affine.point (RatioMark.linear s) c R (extend w.2)

def defects (k : ℕ) (α δ : ℝ) :=
  let Q := law p i R L
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map (recorded i R L hL).aemeasurable
  localShortfall Q (observation s c i R) k δ α (label Prod.fst)

def finiteProfile (α δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ B : ℕ, ∀ i R : ℕ, B ≤ R →
    ∀ L : Path A → K → Fin 7, ∀ hL : Measurable L,
    (∫ w, defects p s c i R L hL k α δ w ∂law p i R L) ≤ ε*k

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem observation_eq (x : Path A) :
    observation s c i R (record i R L x) = Natural.B s c R x := by
  change Natural.B s c R (extend (block 0 R x)) = _
  exact Natural.same_translation (read_extend _)

end CutOverlaps.Dictionary.StationaryCut
