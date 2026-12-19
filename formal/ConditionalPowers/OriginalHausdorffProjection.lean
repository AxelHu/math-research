import ConditionalPowers.OriginalPlaneSetPassage
import ConditionalPowers.OriginalCountablePlanes
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace ConditionalPowers.OriginalHausdorffProjection
open OriginalCountablePlanes OriginalPlaneSetPassage
variable {Z:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
/-- Original set conclusion from the countable §7 compact-image
approximation and the *measure* theorem for each approximant. Each may
have its own source family and rank obstructions. The common parameter
q is the generic rank minus k, unchanged by affine reparametrization. -/
theorem set {k b q:ℕ} (Y:Set Z) (t:ℝ) (dimY:dimH Y=ENNReal.ofReal t) (tk:(k:ℝ)<t)
    (μ:ℕ→Measure Z) [∀ n,IsProbabilityMeasure (μ n)]
    (C:ℕ→Set Z) (hc:∀ n,IsCompact (C n)) (sub:∀ n,C n⊆Y) (car:∀ n,∀ᵐ x ∂μ n,x∈C n)
    (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (meas:∀ n,(k:ℝ)<d n → Except k ((b-(⌈d n⌉₊-k):ℕ):ℝ≥0∞) ((b-q:ℕ):ℝ≥0∞)
      (fun K=>Good (μ n) (d n-k) K)):
    Except k ((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ((b-q:ℕ):ℝ≥0∞)
      (fun K=>SetLaw Y (ENNReal.ofReal (t-k)) K):=by
  obtain ⟨N,tail⟩:=OriginalCountablePlanes.tail tk d lim
  let P:=fun (n:ℕ) (K:Submodule ℝ Z)=>Good (μ (n+N)) (d (n+N)-k) K
  have per (n:ℕ):Except k ((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ((b-q:ℕ):ℝ≥0∞) (P n):=by
    obtain ⟨B,R,ct,bd,mr,rd,good⟩:=meas (n+N) (tail n).1
    refine ⟨B,R,ct,bd.trans ?_,mr,rd,good⟩
    exact_mod_cast Nat.sub_le_sub_left (Nat.sub_le_sub_right (tail n).2 k) b
  obtain ⟨B,R,ct,bd,mr,rd,good⟩:=OriginalCountablePlanes.all P per
  refine ⟨B,R,ct,bd,mr,rd,?_⟩
  intro K rk outside
  exact pass Y K rk (fun n=>μ (n+N)) (fun n=>C (n+N)) (fun n=>hc _) (fun n=>sub _) (fun n=>car _)
    t dimY (fun n=>d (n+N)) (lim.comp (tendsto_add_atTop_nat N)) (good K rk outside)
#print axioms set
end ConditionalPowers.OriginalHausdorffProjection
