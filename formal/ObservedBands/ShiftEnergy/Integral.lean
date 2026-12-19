import ObservedBands.ShiftEnergy.Joint

/-! Fubini in both directions with no implicit convention about
nonintegrable integrals. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric
universe u v w
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
  [FiniteDimensional ℝ X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {I : Type u} [Fintype I] {Ω : Type v}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure V} [IsFiniteMeasure ν]
  {σ : Measure X} [IsFiniteMeasure σ] {S : Set X} {A B J H C D P Q M k δ γ τ ρ W R : ℝ} {N : ℕ}
  {w : I → ℝ} {ξ : Ω → I → X} {x₀ : X} {T : I → V →L[ℝ] Y}
  {F : I → X →L[ℝ] (V →L[ℝ] Y)} {a : I → Ω → ℂ} {j : Ω → Y}

def powerDensity (ν : Measure V) (w : I → ℝ) (ξ : Ω → I → X)
    (T : I → V →L[ℝ] Y) (F : I → X →L[ℝ] (V →L[ℝ] Y))
    (M : ℝ) (x₀ : X) (j : Ω → Y) (a : I → Ω → ℂ) (z : Ω × X) :=
  ‖signal w (ξ z.1) (affineWave ν T F M x₀ j a z.1) z.2‖^2

theorem integrable_power (hξ : ∀ i, Measurable (fun t => ξ t i))
    (ha : ∀ i, Measurable (a i)) (hj : Measurable j) (hb : ∀ i t, ‖a i t‖≤1) :
    Integrable (powerDensity ν w ξ T F M x₀ j a) (μ.prod σ) := by
  refine (integrable_const ((∑ i, |w i| * ν.real Set.univ)^2)).mono'
    (joint_measurable hξ ha hj).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [powerDensity,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (joint_bound hb z.1 z.2) 2

theorem affine_integral (hcell : AffineCell.{u,v} V Y σ S M k δ γ τ C ρ W Q R H P)
    (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hr : ∀ x∈S, ‖x-x₀‖≤R)
    (hA : 0≤A) (hB : 0≤B) (hJ : 0≤J) (hD : 0≤D) (hn : (N:ℝ)≤J*M^γ)
    (hw : ∀ i, 0≤w i) (ht : ∑ i, w i≤A*M^(-k+τ))
    (hz : ∀ t, Transverse w (ξ t) M⁻¹ (B*M^(-k-3*δ)) N)
    (hξ : ∀ t i l, ‖ξ t i-ξ t l‖≤C*M)
    (hj : Band μ j (ρ*M^2)) (hy : ∀ t, ‖j t‖≤ρ*M^2)
    (hT : ∀ i, Tail ν (T i) M τ D)
    (ha : ∀ i t, ‖a i t‖≤1) (hF : ∀ i, ‖F i‖≤W)
    (hm : ∀ i, Measurable (fun t => ξ t i)) (hm' : ∀ i, Measurable (a i)) :
    let f := powerDensity ν w ξ T F M x₀ j a
    Integrable f (μ.prod σ) ∧ Integrable (fun x => ∫ t, f (t,x) ∂μ) σ ∧
    M^k*(∫ x, ∫ t, f (t,x) ∂μ ∂σ) ≤
      bound A B J (loss (Module.finrank ℝ Y) W ρ H P D)*(∑ i, w i)*M^(-τ) := by
  let f := powerDensity ν w ξ T F M x₀ j a
  have hi : Integrable f (μ.prod σ) := integrable_power hm hm' hj.1 ha
  refine ⟨hi,hi.integral_prod_right,?_⟩
  rw [←integral_prod_symm f hi,integral_prod f hi]
  exact hcell I Ω μ ν x₀ w ξ j T F a A B J D N hs hr hA hB hJ hD hn hw ht hz hξ hj hy hT ha hF

end ShiftEnergy
