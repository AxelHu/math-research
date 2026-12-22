import CutOverlaps.PairCurvePackage
import CutOverlaps.PairCurveSeparated

/-! A uniformly varying pair is enough, including on a
disconnected support inside a larger complex realization. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

variable (L : Bool → Word A l) (origin : (0:𝕜) ∈ Z)

variable {i j : A} (fixed : f i 0 = 0) (moves : f j 0 ≠ 0)
    (v : Variation (scalar f Z L))

include d v origin moves in
theorem different : L false ≠ L true := by
  intro same
  have h := (v.bounds (fun _ : Fin 0 => j) _ (d.forward j origin) _ origin).1
  have pos := mul_pos v.pos (dist_pos.mpr moves)
  simp only [scalar,signal,same,sub_self,abs_zero] at h
  exact pos.not_ge h

include d v origin fixed moves in
theorem finite_angles [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {E : Set 𝕜}
    (r : Realized f E Unit) (coded : ∀ y, (r.observation.point y).val ∈ Z)
    (p : Process A) (hp : p.Positive) : Geometric.FiniteAngles p r.observation (Angles.modulus 𝕜) :=
  angles d L origin r coded p hp (different d L origin moves v)
    (v.separated d origin fixed moves)

end CutOverlaps.Curve
