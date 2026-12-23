import CutOverlaps.PlaceSelectLocateFinal
import CutOverlaps.PlaceSelectBaselineFinal
import CutOverlaps.PacketGainFreshLaw
noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
namespace Pack
open Cells DistinctPressure DistinctPressure.PacketGain TestGeometry
variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)
local notation "run" => RealMultipliers.word φ
open Line
def seed (x : Path q.R) : K := ⟨q.point φ x,q.mem p x⟩
theorem seed_measurable : Measurable (q.seed p) := (q.measurable p).subtype_mk
def seedLaw := q.paths.map (q.seed p)
instance seed_probability : IsProbabilityMeasure (q.seedLaw p) :=
  Measure.isProbabilityMeasure_map (q.seed_measurable p).aemeasurable
theorem seed_map : MeasurePreserving (q.seed p) q.paths (q.seedLaw p) :=
  ⟨q.seed_measurable p,rfl⟩
theorem seed_ahead (x y : Path q.R) (same : ∀ i, 0 ≤ i → x i = y i) :
    q.seed p x = q.seed p y := by
  apply Subtype.ext
  change q.point φ x = q.point φ y
  rw [q.value p,q.value p]
  exact congrArg Subtype.val ((q.model p).observation.reads_future
    (q.model p).observation.on_core x y same)
variable {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure Y}
omit [Fintype A] in
theorem forward_split {u : Path q.R → X} {v : Path q.R → Y}
    (n : ℕ) (source : MeasurePreserving u q.paths μ)
    (next : MeasurePreserving v q.paths ν)
    (first : ∀ x y, block 0 n x = block 0 n y → u x = u y)
    (future : ∀ x y, (∀ i, 0 ≤ i → x i = y i) → v x = v y) :
    MeasurePreserving (fun w => (u w,v (shift n w))) q.paths (μ.prod ν) := by
  have cut : MeasurePreserving (splice n) (q.paths.prod q.paths) q.paths :=
    ⟨measurable_splice _,independent_splice q.ν _⟩
  have keep : MeasurePreserving (shift n) q.paths q.paths :=
    shift_preserving (bernoulli q.ν) n
  have split := source.prod (next.comp keep)
  let pair := fun w => (u w,v (shift n w))
  have meas : Measurable pair := source.measurable.prodMk (next.comp keep).measurable
  have same : pair ∘ (splice n) = Prod.map u (v ∘ shift n) := by
    funext z
    apply Prod.ext
    · apply first
      funext i
      have lt : (i.val:ℤ) < n := by exact_mod_cast i.isLt
      simp only [block,Nat.cast_zero,zero_add,splice,if_pos lt]
    · apply future
      intro i hi
      simp only [shift,splice,if_neg (show ¬ i + (n:ℤ) < n by omega)]
  refine ⟨meas,?_⟩
  change q.paths.map pair = _
  rw [← cut.map_eq,Measure.map_map meas cut.measurable,same]
  exact split.map_eq
theorem seed_after (n : ℕ) :
    MeasurePreserving (fun w => (block 0 n w,q.seed p (shift n w))) q.paths
      ((q.roll n).prod (q.seedLaw p)) :=
  q.forward_split n (q.roll_map n) (q.seed_map p) (fun _ _ h => h) (q.seed_ahead p)
theorem seed_joint :
    MeasurePreserving (fun w => (w 0,q.seed p (shift 1 w))) q.paths
      (q.ν.prod (q.seedLaw p)) := by
  apply q.forward_split 1 q.head_map (q.seed_map p) _ (q.seed_ahead p)
  intro x y h
  simpa [block] using congrFun h 0
end Pack
end CutOverlaps.History.Sets
