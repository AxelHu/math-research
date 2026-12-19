import MultiplicativeConvolutions.GlobalAnalyticSublevel
import MultiplicativeConvolutions.StationaryLawInfiniteSupport

/-! The paper's non-point self-similar source gives genuinely infinite
centered support; this input is not taken as an analytic certificate. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCenteredSupport
open Set Finset MeasureTheory
open MultiplicativeConvolutions.UniformSubsystemLaw
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.StationaryLawInfiniteSupport
open MultiplicativeConvolutions.SetProductReduction
open scoped ENNReal
variable {E : Set ℝ} {m : ℕ}

theorem centered_stationary (S : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (b s : Fin m→ℝ) (h : ∀ j x,(S.S j).map x=b j+s j*x)
    (hw : ∀ j,0<μ {j}) (hs : ∀ j,0 < abs (s j) ∧ abs (s j) < 1) : AffineStationary (centeredLaw S μ) := by
  let M := Measure.mapₗ (centeredCode S)
  let B (j : Fin m) := b j+s j*S.center-S.center
  have hc := centeredCode_measurable S
  have H (j : Fin m) : M ((law μ).map (prepend j))=(centeredLaw S μ).map (fun y=>B j+s j*y) := by
    change Measure.mapₗ (centeredCode S) ((law μ).map (prepend j))=_
    rw [Measure.mapₗ_apply_of_measurable hc,Measure.map_map hc (prepend_measurable j),centeredLaw,
      Measure.map_map (by fun_prop : Measurable (fun y : ℝ=>B j+s j*y)) hc]
    apply congrArg (fun f=>(law μ).map f)
    funext w
    change S.code (prepend j w)-S.center=B j+s j*(S.code w-S.center)
    rw [S.code_shift]
    change (S.S j).map (S.code w)-S.center=_
    rw [h];dsimp only [B];ring
  refine ⟨m,fun j=>μ {j},B,s,fun j=>⟨hw j,hs j⟩,?_,?_⟩
  · simpa only [Set.mem_univ,if_true,measure_univ] using mixture_singletons μ (univ:Set (Fin m))
  · calc
      _ = M (law μ) := (Measure.mapₗ_apply_of_measurable hc _).symm
      _ = M (∑ j : Fin m,μ {j} • (law μ).map (prepend j)) := congrArg M (head_tail μ)
      _ = _ := by simp only [_root_.map_sum,map_smul,H]

theorem centered_infinite (S : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (b s : Fin m→ℝ) (h : ∀ j x,(S.S j).map x=b j+s j*x)
    (hw : ∀ j,0<μ {j}) (hs : ∀ j,0 < abs (s j) ∧ abs (s j) < 1)
    (hn : (centeredLaw S μ).support.Nontrivial) : (centeredLaw S μ).support.Infinite :=
  infinite_support_of_nontrivial_stationary (centered_stationary S μ b s h hw hs) hn

end MultiplicativeConvolutions.OriginalCenteredSupport
