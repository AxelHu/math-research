import MultiplicativeConvolutions.RowSpaceTransversality
import MultiplicativeConvolutions.ActualDifferentialRows

/-! Row-space transversality for the Fréchet differential of the
actual analytic map, stated with the metric distance to its row span. -/
noncomputable section
namespace MultiplicativeConvolutions.DifferentialTransversality
open Set Metric Finset Matrix MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.RowSpaceTransversality
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {m r : ℕ} [NeZero m]

theorem differential_row_distance_sublevel
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→(Fin r→ℝ)) (hAnalytic : AnalyticOnNhd ℝ F Ω)
    (hrank : ∀ v : I→ℝ,‖v‖=1 → ∃ z∈Ω,∀ y : Fin r→ℝ,∃ x, v ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ (v : I→ℝ),‖v‖=1 → ∀ u>0,
      (Measure.pi (fun i=>rawLaw (S i) (μ i))).real
        {x∈K | Metric.infDist v (Submodule.span ℝ (Set.range (differentialMatrix F x).row))≤u}≤C*u^α := by
  obtain ⟨α,C,hα,hC,H⟩ := row_space_sublevel E S μ hμ b s h hs ha hA hB0 hB hΩ hpΩ hK hKΩ
    (differentialMatrix F) (differentialMatrix_analytic hAnalytic)
    (by simpa only [differentialMatrix_mulVec] using hrank)
  refine ⟨α,C*(2:ℝ)^α,hα,mul_pos hC (by positivity),?_⟩
  intro v hv u hu
  refine (measureReal_mono ?_).trans ((H v hv (2*u) (by positivity)).trans_eq ?_)
  · rintro x ⟨hx,hx'⟩
    let W := Submodule.span ℝ (Set.range (differentialMatrix F x).row)
    have hW : (W : Set (I→ℝ)).Nonempty := ⟨0,W.zero_mem⟩
    have hNear : Metric.infDist v W<2*u := hx'.trans_lt (by linarith only [hu])
    obtain ⟨w,hw,hd⟩ := (Metric.infDist_lt_iff hW).mp hNear
    exact ⟨hx,w,hw,(dist_eq_norm v w ▸ hd).le⟩
  · rw [Real.mul_rpow (by positivity : (0:ℝ)≤2) hu.le,mul_assoc]

end MultiplicativeConvolutions.DifferentialTransversality
