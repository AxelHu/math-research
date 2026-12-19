import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic
noncomputable section
open MeasureTheory Function
namespace ConditionalPowers.OriginalGraphOutputChart
/-- Relabel two actual ordered edge lists as their concatenation, including the empty lists. -/
def chart (k s:ℕ):((Fin k→ℝ)×(Fin s→ℝ)) ≃ᵐ (Fin (k+s)→ℝ):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin k⊕Fin s=>ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin (k+s)=>ℝ) finSumFinEquiv)
theorem volume_chart (k s:ℕ):MeasurePreserving (chart k s) volume volume:=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin k⊕Fin s=>ℝ)).trans
    (volume_measurePreserving_piCongrLeft (fun _:Fin (k+s)=>ℝ) finSumFinEquiv)
theorem lip (k s:ℕ):LipschitzWith 1 (chart k s):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  obtain ⟨j,rfl⟩:=(finSumFinEquiv (m:=k) (n:=s)).surjective i
  change dist ((MeasurableEquiv.piCongrLeft (fun _:Fin (k+s)=>ℝ) finSumFinEquiv) _ (finSumFinEquiv j)) ((MeasurableEquiv.piCongrLeft (fun _:Fin (k+s)=>ℝ) finSumFinEquiv) _ (finSumFinEquiv j))≤_
  simp only [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl j => exact (dist_le_pi_dist x.1 y.1 j).trans (le_max_left _ _)
  | inr j => exact (dist_le_pi_dist x.2 y.2 j).trans (le_max_right _ _)
#print axioms volume_chart
#print axioms lip
end ConditionalPowers.OriginalGraphOutputChart
