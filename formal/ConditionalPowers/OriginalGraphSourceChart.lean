import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic
noncomputable section
open MeasureTheory Function Set
namespace ConditionalPowers.OriginalGraphSourceChart
variable {E:Type*} [MeasurableSpace E]
/-- Append one free vertex to a genuine finite configuration. Its coordinate is last; it is not a new independent output coordinate. -/
def chart (n:ℕ):((Fin n→E)×E)≃ᵐ(Fin (n+1)→E):=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>E) (Fin.last n)).symm
theorem law (n:ℕ) (μ:Measure E) [SigmaFinite μ]:
    MeasurePreserving (chart (E:=E) n) ((Measure.pi (fun _:Fin n=>μ)).prod μ) (Measure.pi (fun _:Fin (n+1)=>μ)):=
  Measure.measurePreserving_swap.trans (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) (Fin.last n)).symm
theorem isometry [MetricSpace E] (n:ℕ):Isometry (chart (E:=E) n):=by
  apply isometry_iff_dist_eq.mpr
  intro x y
  let e:=chart (E:=E) n
  have hlast (w:(Fin n→E)×E):e w (Fin.last n)=w.2:=Fin.insertNth_apply_same (α:=fun _:Fin (n+1)=>E) (Fin.last n) w.2 w.1
  have hrest (w:(Fin n→E)×E) (i:Fin n):e w ((Fin.last n).succAbove i)=w.1 i:=Fin.insertNth_apply_succAbove (α:=fun _:Fin (n+1)=>E) (Fin.last n) w.2 w.1 i
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).2
    refine (Fin.forall_iff_succAbove (P:=fun i=>dist (e x i) (e y i)≤dist x y) (Fin.last n)).2 ?_
    constructor
    · change dist (e x _) (e y _)≤_;rw [hlast,hlast];exact le_max_right _ _
    · intro i;rw [hrest,hrest]
      exact (dist_le_pi_dist x.1 y.1 i).trans (le_max_left _ _)
  · change max (dist x.1 y.1) (dist x.2 y.2)≤dist (e x) (e y)
    apply max_le
    · apply (dist_pi_le_iff dist_nonneg).2
      intro i;rw [←hrest x i,←hrest y i];exact dist_le_pi_dist _ _ _
    · rw [←hlast x,←hlast y];exact dist_le_pi_dist _ _ _
#print axioms law
#print axioms isometry
end ConditionalPowers.OriginalGraphSourceChart
