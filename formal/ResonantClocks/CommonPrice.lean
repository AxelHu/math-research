import ResonantClocks.DerivativePrices
import ResonantClocks.ClassEntropy

/-! An alternative proof of the common-price proposition in paper 164.
The two dimension inputs are linear: the test formula for every linear
observation and the nested formula for invariant quotients. In particular
the nonlinear dimension theorem is not an assumption here. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module ResonantClocks.LabelPrice

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] {H : Set (Y →ₗ[ℝ] Y)}
    {q h : Submodule ℝ Y → ℝ}

def QuotientPrices (H : Set (Y →ₗ[ℝ] Y)) (q h : Submodule ℝ Y → ℝ) : Prop :=
  ∀ V, Stable H V → ∃ W, Stable H W ∧ V ≤ W ∧
    q V = (finrank ℝ W : ℝ) - finrank ℝ V + h W ∧
    ∀ T, Stable H T → V ≤ T → q V ≤ (finrank ℝ T : ℝ) - finrank ℝ V + h T

theorem substitute {X : Type*} [Nonempty X] (L : X → Y →ₗ[ℝ] Z)
    (hQ : QuotientPrices H q h) {d : ℝ}
    (ha : attains H (fun V => (maximumRank L V : ℝ) + q V) d) :
    attains H (fun V => (maximumRank L V : ℝ) + h V) d := by
  obtain ⟨⟨V,hV,he⟩,hl⟩ := ha
  obtain ⟨W,hW,hw,hm⟩ := substitute_quotient_minimum L (Stable H) q h hQ V hV
    (fun T hT => he.le.trans (hl T hT))
  have eq := hw.symm.trans he
  exact ⟨⟨W,hW,eq⟩,fun T hT => eq.ge.trans (hm T hT)⟩

theorem linear_substitute (L : Y →ₗ[ℝ] Z) (hQ : QuotientPrices H q h) {d : ℝ}
    (ha : attains H (fun V => (finrank ℝ (V.map L) : ℝ) + q V) d) :
    attains H (fun V => (finrank ℝ (V.map L) : ℝ) + h V) d := by
  have he (V : Submodule ℝ Y) : maximumRank (fun _ : Unit => L) V = finrank ℝ (V.map L) := by
    simp [maximumRank]
  have hb : attains H (fun V => (maximumRank (fun _ : Unit => L) V : ℝ) + q V) d := by
    simpa only [he] using ha
  simpa only [he] using substitute (fun _ : Unit => L) hQ hb

end ResonantClocks.LabelTests

namespace ResonantClocks.LabelTests
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open scoped ENNReal

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))


open PadicOverlap Module ResonantClocks.Sublevel ResonantClocks.LabelPrice

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]

theorem common_price (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsConnected Ω)
    (G : (∀ i, E i) → Z) (hG : AnalyticOnNhd ℝ G Ω)
    (H : Set ((∀ i, E i) →ₗ[ℝ] (∀ i, E i)))
    (B : ∀ j n, W j n → X j n → ∀ i, E i) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)
    {q h : Submodule ℝ (∀ i, E i) → ℝ} (hl : HasPrices H B μ time h)
    (hQ : QuotientPrices H q h)
    (d : ((∀ i, E i) →L[ℝ] Z) → ℝ) (s : ℝ)
    (linear : ∀ L : (∀ i, E i) →L[ℝ] Z,
      attains H (fun V => (finrank ℝ (V.map L.toLinearMap) : ℝ) + q V) (d L))
    (minimum : attains H (fun V => (maximumRank
      (fun a : Ω => (fderiv ℝ G a.val).toLinearMap) V : ℝ) + q V) s) :
    ∀ᵐ x ∂(law D).restrict Ω, d (fderiv ℝ G x) = s := by
  letI : Nonempty Ω := hΩ.nonempty.to_subtype
  exact derivative_price D hf ho hΩ.isPreconnected G hG H B μ time hl d s
    (fun L => linear_substitute L.toLinearMap hQ (linear L)) (substitute _ hQ minimum)

end ResonantClocks.LabelTests
