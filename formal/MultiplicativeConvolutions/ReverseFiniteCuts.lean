import MultiplicativeConvolutions.ScalarExactInputs
import MultiplicativeConvolutions.ReverseCutGeometry

/-! The strict reverse cut implies singularity for the actual original product law. Nonaffineness is unnecessary on this side. -/
noncomputable section
namespace MultiplicativeConvolutions.ReverseFiniteCuts
open Set MeasureTheory Filter Topology Metric Module Matrix
open MultiplicativeConvolutions.ReverseCutGeometry MultiplicativeConvolutions.ScalarExactInputs
open MultiplicativeConvolutions.LocalToLowerEntropy MultiplicativeConvolutions.BareAffineSystem
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.SeparableDifferential MultiplicativeConvolutions.CutFromPerturbations
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.CoordinateBallEnergy DiagonalDimension
variable {I : Type*} [Fintype I] [DecidableEq I] {n : I→ℕ} [∀ i,NeZero (n i)] {q : ℕ}
theorem reverse_finite_cut (b s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (A : Matrix (Fin q) I ℝ) (S : Finset I) {Ω : I→Set ℝ} (ho : ∀ i,IsOpen (Ω i))
    {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i))
    (hcut : (cutRank (column A) S:ℝ)+weight (fun i=>lowerDimension (laws b s hs μ i)) Sᶜ<q) :
    ((Measure.pi (laws b s hs μ)).restrict (box Ω)).map (fun x=>eucl (separated A φ x)) ⟂ₘ volume:=by
  let C (i : I):=invariantCode (b i) (s i) (hs i)
  let ν:=laws b s hs μ
  letI (i : I) : IsProbabilityMeasure (ν i):=inferInstanceAs (IsProbabilityMeasure (MultiplicativeConvolutions.GlobalAnalyticSublevel.rawLaw (C i) (μ i)))
  have he (i) : ∃ d : ℝ,0≤d ∧ ∀ᵐ x ∂ν i,Tendsto (localSlope (ν i) x) (𝓝[>] 0) (𝓝 d):=
    exact_dimension (C i) (μ i) (b i) (s i) (map_formula (b i) (s i) (hs i)) (hs i) (hp i) (hn i)
  choose d hd hl using he
  have hw (i) : d i≤lowerDimension (ν i):=
    local_le_lower (ν i) ⌈(C i).D+|(C i).center|⌉₊ (original_bound (C i) (μ i) _ (Nat.le_ceil _)) (hl i)
  exact reverse_geometry ν A S ho hf (fun i=>lowerDimension (ν i)) d hd hw hl hcut
end MultiplicativeConvolutions.ReverseFiniteCuts
