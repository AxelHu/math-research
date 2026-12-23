import CutOverlaps.PlaceSelectMeshSystem

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

include p

theorem tends (w : Path q.R) :
    Tendsto (fun n : ℕ => composeMaps (q.map φ) n w 0) atTop
      (𝓝 ((q.model p).observation.point w).val) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  let u : I := ⟨0,interior_subset p.room⟩
  have h := continuous_subtype_val.continuousAt.tendsto.comp ((q.system p).shrinking.tends u w)
  exact h.congr' (Eventually.of_forall fun n => (q.system p).value n w u)

theorem value (w : Path q.R) : q.point φ w = ((q.model p).observation.point w).val :=
  (q.tends p w).limUnder_eq

theorem mem (w : Path q.R) : q.point φ w ∈ K := by
  rw [q.value p]
  apply p.core.compact.isClosed.mem_of_tendsto (q.tends p w)
  refine Eventually.of_forall fun n => ?_
  rw [← q.row_path]
  exact p.core.stable _ p.zero

theorem measurable : Measurable (q.point φ) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp p.compact
  let u : I := ⟨0,interior_subset p.room⟩
  rw [funext (q.value p)]
  exact measurable_subtype_coe.comp ((q.system p).shrinking.point_measurable u)

theorem split (k : ℕ) (w : Path q.R) :
    RealMultipliers.word φ (q.row (block 0 k w)) (q.point φ (shift k w)) = q.point φ w := by
  rw [q.row_path, q.value p, q.value p]
  exact ((q.system p).value k w ((q.model p).observation.point (shift k w))).symm.trans
    (congrArg Subtype.val ((q.model p).observation.word k w))

end Pack

end CutOverlaps.History.Sets
