import MultiplicativeConvolutions.AnnularEventMeasurability
import MultiplicativeConvolutions.CompactDifferentialBounds
import MultiplicativeConvolutions.SlicedAnnularFourier
import MultiplicativeConvolutions.ProbabilityBadSlices

/-! The original independent input/calendar annular Fourier estimate.
The tiny spectral sets are covered before normalizing and applying
row-space transversality, and the measurable exceptional event is
then integrated using its calendar slices. -/
noncomputable section
set_option maxHeartbeats 1700000
namespace MultiplicativeConvolutions.AnnularFourierEndpoint
open Set Metric Finset Matrix MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.DifferentialTransversality
open MultiplicativeConvolutions.CompactDifferentialBounds
open MultiplicativeConvolutions.CalendarFourierContinuity
open MultiplicativeConvolutions.SparseExceptionalAllArms
open MultiplicativeConvolutions.SparseFourierBoxes
open MultiplicativeConvolutions.SlicedAnnularFourier
open MultiplicativeConvolutions.ProbabilityBadSlices
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.AnnularEventMeasurability
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]


variable [Nonempty I] {m q : ℕ} [NeZero m]

theorem annular_sparse_fourier_decay
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→(Fin q→ℝ)) (hF : AnalyticOnNhd ℝ F Ω)
    (hrank : ∀ v : I→ℝ,‖v‖=1 → ∃ z∈Ω,∀ y : Fin q→ℝ,∃ x, v ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y)
    (hFull : ∀ x∈K,LinearIndependent ℝ (differentialMatrix F x).row)
    (r : I→ℕ) (ν : ∀ i,Measure (Fin (r i))) [∀ i,IsProbabilityMeasure (ν i)]
    (s' : ∀ i,Fin (r i)→ℝ) (hs' : ∀ i j,0 < |s' i j|)
    {a' b' : ℝ} (ha' : 0<a') (hA' : ∀ i j,a'≤clockDuration (s' i) j)
    (hb' : 0≤b') (hB' : ∀ i j,clockDuration (s' i) j≤b')
    (Δ : I→ℝ) (hΔ : ∀ i,Δ i≠0) (G : ∀ i,Set (Fin (r i)))
    (hG : ∀ i,(ν i).real (G i)ᶜ<1)
    {a₀ A₁ D : ℝ} (ha₀ : 0<a₀) (hD : 0<D) :
    ∃ δ c C R₀ : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 1≤R₀ ∧ ∀ R≥R₀,
      ∀ L : (I→ℝ)≃L[ℝ](I→ℝ), ‖L.toContinuousLinearMap‖≤D →
        ‖L.symm.toContinuousLinearMap‖≤D →
      ((Measure.pi (fun i=>law (ν i))).prod (Measure.pi (fun i=>rawLaw (S i) (μ i)))).real
        (annularEvent s' Δ G K (differentialMatrix F) L (a₀*R) (A₁*R) (R^(-δ)))≤C*R^(-c) := by
  classical
  let A := differentialMatrix F
  let P := Measure.pi (fun i=>rawLaw (S i) (μ i))
  let Q := Measure.pi (fun i=>law (ν i))
  obtain ⟨α,P₀,hα,hP₀,hTube⟩ := differential_row_distance_sublevel E S μ hμ b s h hs
    ha hA hB0 hB hΩ hpΩ hK hKΩ F hF hrank
  have hACont (i j) : ContinuousOn (fun x=>A x i j) Ω := (differentialMatrix_analytic hF i j).continuousOn
  have hInd (x : I→ℝ) (hx : x∈K) (ξ : Fin q→ℝ) (hξ : ξ ᵥ* A x=0) : ξ=0 := by
    rw [Matrix.vecMul_eq_sum] at hξ
    exact funext (fun i=>(Fintype.linearIndependent_iff.mp (hFull x hx)) ξ hξ i)
  obtain ⟨ℓ₀,D₀,hℓ₀,hD₀,hBounds⟩ := compact_vecMul_bounds hK A (fun i j=>(hACont i j).mono hKΩ) hInd
  let ℓ := ℓ₀*a₀
  have hℓ : 0<ℓ := mul_pos hℓ₀ ha₀
  let M := D*D₀*A₁
  let γ := α/(2*((Fintype.card I:ℝ)+1))
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hRate : γ*(Fintype.card I:ℝ)≤α/2 := by
    have H : γ*(((Fintype.card I):ℝ)+1)=α/2 := by dsimp [γ]; field_simp
    linarith only [H,hγ]
  obtain ⟨δ,c₁,R₁,hδ,hc₁,hR₁,H⟩ := sparse_exceptional_all_arms r ν s' hs' ha' hA' hb' hB' G hG Δ hΔ hγ M
  let c := min c₁ (α/2)
  let C₀ := P₀*(2*D/ℓ)^α
  let R₀ := max R₁ (2*D/ℓ)
  refine ⟨δ,c,(Fintype.card I:ℝ)+C₀,R₀,hδ,lt_min hc₁ (half_pos hα),by dsimp [C₀]; positivity,
    hR₁.trans (le_max_left _ _),?_⟩
  intro R hR L hL hLs
  have hRR₁ := (le_max_left _ _).trans hR
  have hRR := hR₁.trans hRR₁
  have hR0 : 0<R := zero_lt_one.trans_le hRR
  have hLarge : 2*D≤ℓ*R := by
    have H' := (div_le_iff₀ hℓ).mp ((le_max_right R₁ _).trans hR)
    linarith only [H']
  obtain ⟨U,hU,hUProb,hCover⟩ := H R hRR₁
  let V := annularEvent s' Δ G K A L (a₀*R) (A₁*R) (R^(-δ))
  have hMeas : MeasurableSet V :=
    measurable_annularEvent s' hs' ha' hA' Δ G hΩ hK.isClosed hKΩ A hACont L _ _ _
  have hSlice (ω) (hω : ω∉U) : P.real (Prod.mk ω ⁻¹' V)≤C₀*R^(-(α/2)) := by
    choose C' hCnt hCov using hCover ω hω
    let w := calWeights s' Δ G ω
    have hw (i : I) : Summable (fun j=>|w i j|) :=
      sparseWeights_summable (s' i) (ω i) (hs' i) ha' (hA' i) (Δ i) _
    have HR := annular_slice_bound P K A L w hw C'
      (N:=R^γ) (α:=α) (P:=P₀) (D:=D) (ℓ:=ℓ) (η:=a₀*R) (R:=R)
      hP₀.le hD hℓ hR0 hLarge hLs hCnt hCov hTube
    refine (measureReal_mono ?_).trans (HR.trans
      (absorb_box_count_at_scale hP₀.le hD hℓ hRate hRR))
    rintro x ⟨hx,ξ,hξ0,hξ1,hTest⟩
    have hlower : ℓ*R≤‖ξ ᵥ* A x‖ :=
      (show ℓ*R≤ℓ₀*‖ξ‖ from by dsimp [ℓ]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hξ0 hℓ₀.le).trans
        ((hBounds x hx ξ).1)
    have hupper : ‖L (ξ ᵥ* A x)‖≤M*R := by
      calc
        _ ≤ ‖L.toContinuousLinearMap‖*‖ξ ᵥ* A x‖ := L.toContinuousLinearMap.le_opNorm _
        _ ≤ D*(D₀*‖ξ‖) := mul_le_mul hL (hBounds x hx ξ).2 (norm_nonneg _) hD.le
        _ ≤ D*(D₀*(A₁*R)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ1 hD₀.le) hD.le
        _ = _ := by dsimp [M]; ring
    exact ⟨hx,ξ,hξ0,hlower,hupper,hTest⟩
  have Hp := product_probability_bad_slices Q P hMeas hU
    (d:=C₀*R^(-(α/2))) (by dsimp [C₀]; positivity) hSlice
  refine Hp.trans ?_
  have hpow₁ : R^(-c₁)≤R^(-c) := Real.rpow_le_rpow_of_exponent_le hRR (neg_le_neg (min_le_left _ _))
  have hpow₂ : R^(-(α/2))≤R^(-c) := Real.rpow_le_rpow_of_exponent_le hRR (neg_le_neg (min_le_right _ _))
  rw [add_mul]
  exact add_le_add (hUProb.trans (mul_le_mul_of_nonneg_left hpow₁ (by positivity)))
    (mul_le_mul_of_nonneg_left hpow₂ (by dsimp [C₀]; positivity))

end MultiplicativeConvolutions.AnnularFourierEndpoint
