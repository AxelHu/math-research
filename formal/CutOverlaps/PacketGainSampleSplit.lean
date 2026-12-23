import CutOverlaps.PacketGainSampleSeed
import CutOverlaps.PacketGainAngleSampling

/-! Coupling a finite prefix and any independent future statistic
to the true stationary path by splicing a pair of copies. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Source
open Line

variable {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure Y} {q : Source K}

theorem forward_split {u : Path q.A → X} {v : Path q.A → Y}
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

variable (q)

theorem seed_after (n : ℕ) :
    MeasurePreserving (fun w => (block 0 n w,q.seed (shift n w))) q.paths
      ((Clock.row q n).prod q.seedLaw) :=
  forward_split (q := q) n ⟨measurable_block 0 n,rfl⟩ q.seed_map
    (fun _ _ h => h) q.seed_ahead

theorem seed_joint :
    MeasurePreserving (fun w => (w 0,q.seed (shift 1 w))) q.paths
      (q.ν.prod q.seedLaw) := by
  apply forward_split (q := q) 1 q.head_map q.seed_map _ q.seed_ahead
  intro x y h
  simpa [block] using congrFun h 0

end Source
end DistinctPressure.PacketGain
