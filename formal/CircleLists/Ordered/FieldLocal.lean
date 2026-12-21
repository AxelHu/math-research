import CircleLists.Ordered.TraceRemainder

/-! Cell support of a measurable field passes to the derived rows and the exact scale decomposition. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (S : ℝ → H →L[ℂ] E) (b : ℝ → ℝ)

variable {ν S b}

theorem Field.op_local (f : Field ν S b) {D : H →L[ℂ] H}
    (hd : ∀ᵐ u ∂ν, (S u).comp D = S u) : f.op.comp D = f.op := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [hd,f.pack_rep (D x),f.pack_rep x] with u he hv hw
  change f.pack (D x) u = f.pack x u
  rw [hv,hw,←ContinuousLinearMap.comp_apply,he]

theorem Field.row_local (f : Field ν S b) {D : H →L[ℂ] H}
    (hd : ∀ᵐ u ∂ν, (S u).comp D = S u) (a t : ℝ) :
    (row ν f.op a t).comp D = row ν f.op a t := by
  rw [row,ContinuousLinearMap.comp_assoc,f.op_local hd]

variable {Z I J : Type*} [MeasurableSpace Z] (ρ : Measure Z)
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)] [DecidableEq I]

open Average

theorem spectral_scales {μ : I → Measure ℝ} {c : I → ℝ → ℝ}
    {R : (i : I) → ℝ → Lp ℂ 2 ρ →L[ℂ] K i} (f : ∀ i, Field (μ i) (R i) (c i))
    (a : I → ℝ) (r : ℝ)
    (n : ℕ) (u v : ℕ → Finset I)
    (hu : u 0 = ∅) (hv : ∀ k < n, u (k+1) = u k ∪ v k)
    (t : ℕ → Finset J) (A : ℕ → J → Set Z) (ha : ∀ k j, MeasurableSet (A k j))
    (h1 : ∀ k < n, ∀ᵐ z ∂ρ, load (t k) (A k) z = 1)
    (hs : ∀ k < n, ∀ i ∈ u (k+1),
      ∃ j ∈ t k, ∀ᵐ w ∂μ i, (R i w).comp (cut ρ (ha k j)) = R i w) :
    1 - Hilbert.solve (rows μ a f r) (u n) =
      ∑ k ∈ range n, ∑ j ∈ t k,
        cut ρ (ha k j) * Hilbert.delta (rows μ a f r) (u k) (v k) * cut ρ (ha k j) := by
  apply spatial_scales ρ (rows μ a f r) n u v hu hv t A ha h1
  intro k hk i hi
  obtain ⟨j,hj,h⟩ := hs k hk i hi
  exact ⟨j,hj,(f i).row_local h _ _⟩

end Radial

end CircleLists.Ordered
