import CutOverlaps.HistoryGateDraw

/-! Reordering the independent coordinates does not alter either
the law or the measured entropy given the complete environment. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment} (r : Tail.Draw G)

theorem grouped_weight (M J : ℕ) [NeZero J] (x : Records r M J) :
    law r M J {x} =
      GroupGain.draw (envLaw r J) r.ν M {grouped r M J x} := by
  obtain ⟨s,t,b⟩ := x
  have prod {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
      (μ : Measure A) (ν : Measure B) [SFinite ν] (u : A × B) :
      (μ.prod ν) {u} = μ {u.1} * ν {u.2} := by
    rw [← Measure.prod_prod,singleton_prod_singleton]
  unfold law GroupGain.draw GroupGain.markedDraw indexLaw envLaw endsLaw middleLaw
  rw [prod,prod,prod]
  simp only [grouped,Equiv.coe_fn_mk,GroupGain.copies,Measure.pi_singleton,prod]
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ac_rfl

theorem grouped_map (M J : ℕ) [NeZero J] : MeasurePreserving (grouped r M J)
    (law r M J) (GroupGain.draw (envLaw r J) r.ν M) := by
  have meas : Measurable (grouped r M J) := measurable_of_finite _
  refine ⟨meas,Measure.ext_of_singleton fun w => ?_⟩
  have pre : grouped r M J ⁻¹' {w} = {(grouped r M J).symm w} :=
    Set.ext fun _ => (grouped r M J).apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply meas (measurableSet_singleton _),
    pre,grouped_weight,Equiv.apply_symm_apply]

theorem seen_eq (x y : Records r M J) : y ∈ (seen r M J).atPoint x ↔
    (grouped r M J y).1 = (grouped r M J x).1 := by
  change (y.1,y.2.1) = (x.1,x.2.1) ↔ _
  constructor
  · intro h
    obtain ⟨a,b⟩ := Prod.ext_iff.mp h
    change y.1 = x.1 at a
    change y.2.1 = x.2.1 at b
    simp only [grouped,Equiv.coe_fn_mk,a,b]
  intro h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg (fun z : Env r J × Bool => (z.2,z.1.2)) (congrFun h i)
  exact congrArg (fun z : Env r J × Bool => z.1.1) (congrFun h i)


theorem grouped_entropy (M J : ℕ) [NeZero J] (X : Cells (GroupGain.Draw (Env r J) r.A M)) :
    entropy (law r M J) univ (X.read (grouped_map r M J).measurable) (seen r M J) =
      entropy (GroupGain.draw (envLaw r J) r.ν M) univ X (Dictionary.label Prod.fst) := by
  have mp := grouped_map r M J
  have eq : seen r M J = (Dictionary.label Prod.fst).read mp.measurable :=
    Cells.ext fun x => Set.ext fun y => seen_eq r x y
  rw [eq,read_entropy mp.measurable,mp.map_eq]

end CutOverlaps.History.Gate
