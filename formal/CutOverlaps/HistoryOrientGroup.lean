import CutOverlaps.HistoryOrientDraw
import CutOverlaps.HistoryGatePrice

/-! Reordering gives precisely the independent law in the common
gain theorem. Computing the full price then needs no conditioning. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

namespace ShortGate

variable (s : Split.Draw A) {β α : ℝ}

omit [Fintype A] in
theorem grouped_weight (M J : ℕ) [NeZero J] (x : Records s M J) :
    law s M J {x} =
      Oriented.law s.ν s.ν s.ν J M {grouped s M J x} := by
  obtain ⟨u,t,b⟩ := x
  have prod {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
      (μ : Measure A) (ν : Measure B) [SFinite ν] (u : A × B) :
      (μ.prod ν) {u} = μ {u.1} * ν {u.2} := by
    rw [← Measure.prod_prod,singleton_prod_singleton]
  unfold law Oriented.law GroupGain.draw GroupGain.markedDraw indexLaw selector Shift.env endsLaw middleLaw
  rw [prod,prod,prod]
  simp only [grouped,Equiv.coe_fn_mk,GroupGain.copies,Measure.pi_singleton,prod]
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ac_rfl

omit [Fintype A] in
theorem grouped_map (M J : ℕ) [NeZero J] : MeasurePreserving (grouped s M J)
    (law s M J) (Oriented.law s.ν s.ν s.ν J M) := by
  have meas : Measurable (grouped s M J) := measurable_of_finite _
  refine ⟨meas,Measure.ext_of_singleton fun w => ?_⟩
  have pre : grouped s M J ⁻¹' {w} = {(grouped s M J).symm w} :=
    Set.ext fun _ => (grouped s M J).apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply meas (measurableSet_singleton _),
    pre,grouped_weight,Equiv.apply_symm_apply]


omit [Fintype A] in
theorem grouped_entropy (M J : ℕ) [NeZero J] (X : Cells (Record s.X s.X s.X J M)) :
    entropy (law s M J) univ (X.read (grouped_map s M J).measurable) (seen s M J) =
      entropy (Oriented.law s.ν s.ν s.ν J M) univ X (Dictionary.label Prod.fst) := by
  have mp := grouped_map s M J
  have eq : seen s M J = (Dictionary.label Prod.fst).read mp.measurable := by
    apply Cells.ext
    intro x
    rfl
  rw [eq,read_entropy mp.measurable,mp.map_eq]

omit [Fintype A] in
theorem price (M J : ℕ) [NeZero J] :
    3*M * Dictionary.price s.ν id ≤ Dictionary.price (law s M J) id := by
  have nn : 0 ≤ Dictionary.price (indexLaw M J) id :=
    GroupGain.cost_nonneg _ _
  rw [DistinctPressure.PacketGain.Stage.independent_price (indexLaw M J)
      ((endsLaw s M).prod (middleLaw s M)),
    DistinctPressure.PacketGain.Stage.independent_price (endsLaw s M) (middleLaw s M),
    Gate.price_copies (s.ν.prod s.ν),Gate.price_copies s.ν,
    DistinctPressure.PacketGain.Stage.independent_price s.ν s.ν]
  linarith only [nn]

end ShortGate

end CutOverlaps.History.Oriented
