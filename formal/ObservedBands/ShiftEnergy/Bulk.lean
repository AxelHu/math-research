import ObservedBands.ShiftEnergy.Affine

/-! Actual affine waves for a self-similar parameter law.
All constants are chosen before the scale, the cell, the tail law
and the finite family of prefixes. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric
open scoped ENNReal
universe u v w

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]

def AffineCell (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V]
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (σ : Measure X) (S : Set X) (M k δ γ τ C ρ W Q R H P : ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ν : Measure V) [IsFiniteMeasure ν] (x₀ : X)
    (w : I → ℝ) (ξ : Ω → I → X) (j : Ω → Y) (T : I → V →L[ℝ] Y)
    (F : I → X →L[ℝ] (V →L[ℝ] Y)) (a : I → Ω → ℂ)
    (A B J D : ℝ) (N : ℕ),
    (∀ᵐ x ∂ν, ‖x‖≤Q) → (∀ x∈S, ‖x-x₀‖≤R) →
    0≤A → 0≤B → 0≤J → 0≤D → (N:ℝ)≤J*M^γ →
    (∀ i, 0≤w i) → (∑ i, w i≤A*M^(-k+τ)) →
    (∀ t, Transverse w (ξ t) M⁻¹ (B*M^(-k-3*δ)) N) →
    (∀ t i l, ‖ξ t i-ξ t l‖≤C*M) →
    Band μ j (ρ*M^2) → (∀ t, ‖j t‖≤ρ*M^2) → (∀ i, Tail ν (T i) M τ D) →
    (∀ i t, ‖a i t‖≤1) → (∀ i, ‖F i‖≤W) →
    M^k*energy σ μ w ξ (affineWave ν T F M x₀ j a) ≤
      bound A B J (loss (Module.finrank ℝ Y) W ρ H P D)*(∑ i, w i)*M^(-τ)

variable [BorelSpace X] [FiniteDimensional ℝ X] [Nontrivial X]

theorem self_similar_affine_bulk (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {Λ : Type*} [Fintype Λ] (σ : Measure X) [IsProbabilityMeasure σ]
    (U : Λ → X ≃ₗᵢ[ℝ] X) (b : Λ → X) (p r : Λ → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hσ : σ=∑ i, ENNReal.ofReal (p i) • σ.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ σ.support=⊤)
    {δ γ ρ W Q R : ℝ} (hγ : 0≤γ) (h : γ<3*δ) (hρ : 1≤ρ)
    (hW : 0≤W) (hQ : 0<Q) (hR : 0≤R) :
    ∃ τ H P : ℝ, 0<τ ∧ 0≤H ∧ 0<P ∧ ∀ C : ℝ, ∀ᶠ M : ℝ in atTop,
      ∀ k : ℝ, AffineCell.{u,v} V Y σ σ.support M k δ γ τ C ρ W Q R H P := by
  have hrho := zero_lt_one.trans_le hρ
  obtain ⟨τ,hτ,hc⟩ := self_similar_bulk.{u,v} σ U b p r hp hm hr hσ hSpan hγ h
  obtain ⟨H,hH,hh⟩ := uniform_shift.{v} (stdOrthonormalBasis ℝ V) hQ
    (isCompact_closedBall (0:V) (W*ρ*R)) ⟨0,mem_closedBall_self (by positivity)⟩
    (convex_closedBall _ _)
  obtain ⟨P,hP,hp'⟩ := pair_constant.{w} Y
  refine ⟨τ,H,P,hτ,hH,hP,fun C => ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hc C] with M hM he
  intro k I _ Ω _ μ _ ν _ x₀ w ξ j T F a A B J D N
  exact affine_cell (T:=T) (F:=F) (a:=a) (j:=j) (w:=w) (ξ:=ξ) (x₀:=x₀)
    (he k) hh hp' hH hP.le hW hM hρ

end ShiftEnergy
