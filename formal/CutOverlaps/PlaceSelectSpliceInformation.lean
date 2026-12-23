import CutOverlaps.PlaceSelectSpliceLaw
import CutOverlaps.HistoryRouteExact

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

theorem Pack.head_map (q : Pack A) :
    MeasurePreserving (fun w : Path q.R => w 0) q.paths q.ν :=
  ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℤ => q.ν) 0⟩

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

namespace Layout

variable (s : Layout W a q μ l L)

open Cells

theorem template_free (total : ∑ x, μ x = 1) {R : Cells (Path q.R)} (known : (symbol s.key).refines R) :
    Cells.Separate q.paths (symbol s.target) R := by
  intro w
  let T := (fun y : Path q.R => s.key (y 0)) '' R.atPoint w
  let head := fun y : Path q.R => y 0
  have part : R.atPoint w = head ⁻¹' (s.key ⁻¹' T) := by
    ext y
    refine ⟨fun h => ⟨y,h,rfl⟩,?_⟩
    rintro ⟨z,hz,e⟩
    rw [← R.stable hz]
    exact known z (show y ∈ (symbol s.key).atPoint z from e.symm)
  have target : (symbol s.target).atPoint w = head ⁻¹' (s.target ⁻¹' {s.target (w 0)}) := rfl
  have eq (S : Set q.R) : q.paths.real (head ⁻¹' S) = q.ν.real S :=
    q.head_map.measureReal_preimage (Set.toFinite S).measurableSet.nullMeasurableSet
  rw [part,target,← preimage_inter,eq,eq,eq,s.slice,s.target_marginal,s.key_mass total]

def tag (t : ℕ) := symbol (a.tag t ∘ s.target)

theorem from_target (t : ℕ) : (symbol s.target).refines (s.tag t) :=
  fun x y h => congrArg (a.tag t) (show s.target (y 0) = s.target (x 0) from h)

theorem nested {t u : ℕ} (le : t ≤ u) : (s.tag u).refines (s.tag t) := by
  intro x y h
  have eq : a.tag u (s.target (y 0)) = a.tag u (s.target (x 0)) := h
  change a.tag t (s.target (y 0)) = a.tag t (s.target (x 0))
  rw [a.parent le (s.target (y 0)),a.parent le (s.target (x 0)),eq]

theorem score (x : ℝ) : Cells.entropy q.paths univ (s.tag (depth x)) (blank _) = a.score μ x := by
  rw [tag,symbol_price]
  exact price_on_support q.ν s.target s.target_marginal (a.tag _)

include s in
theorem scores (x : ℝ) : 0 ≤ a.score μ x ∧ a.score μ x ≤ CollisionSum.entropy μ id := by
  rw [←s.score x]
  refine ⟨entropy_nonneg _ MeasurableSet.univ _ _,?_⟩
  have h := Dictionary.Shared.monotone q.paths (s.from_target (depth x)) (blank _)
  rw [symbol_price] at h
  exact h.trans_eq (price_on_support q.ν s.target s.target_marginal id)

include s in
theorem total_bound : CollisionSum.entropy μ id ≤ Pressure.bits M * n := by
  letI : Nonempty X := ⟨s.target (Classical.arbitrary _)⟩
  have h := Route.choices q.ν s.target
  have high := Real.log_le_log (by positivity : 0 < (Fintype.card X:ℝ))
    (show (Fintype.card X:ℝ) ≤ (M:ℝ)^n by exact_mod_cast a.card)
  rw [← price_on_support q.ν s.target s.target_marginal id]
  exact h.trans ((div_le_div_of_nonneg_right high Pressure.log_two_pos.le).trans_eq
    (by rw [Real.log_pow,Pressure.bits]; ring))

end Layout
end Shield

end CutOverlaps.History.Sets
