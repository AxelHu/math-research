import CircleLists.Ordered.CellLocal

/-! Actual pin-space decomposition for each measurable partition and rows carried by individual cells. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace


variable {Z I J : Type*} [MeasurableSpace Z] (ρ : Measure Z)
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)] [DecidableEq I]

theorem spatial_scales (P : (i : I) → Lp ℂ 2 ρ →L[ℂ] K i)
    (n : ℕ) (u v : ℕ → Finset I)
    (hu : u 0 = ∅) (hv : ∀ k < n, u (k+1) = u k ∪ v k)
    (t : ℕ → Finset J) (A : ℕ → J → Set Z) (ha : ∀ k j, MeasurableSet (A k j))
    (h1 : ∀ k < n, ∀ᵐ z ∂ρ, load (t k) (A k) z = 1)
    (hs : ∀ k < n, ∀ i ∈ u (k+1),
      ∃ j ∈ t k, (P i).comp (cut ρ (ha k j)) = P i) :
    1 - Hilbert.solve P (u n) =
      ∑ k ∈ range n, ∑ j ∈ t k,
        cut ρ (ha k j) * Hilbert.delta P (u k) (v k) * cut ρ (ha k j) := by
  apply Hilbert.exact_scales P n u v hu hv t (fun k j => cut ρ (ha k j))
  · exact fun k hk => cut_complete ρ (t k) (A k) (ha k) (h1 k hk)
  · exact fun k _ j _ => cut_self ρ (ha k j)
  · exact fun k _ j _ => cut_idem ρ (ha k j)
  · exact fun k hk _ hj i hi =>
      on_or_off ρ (t k) (A k) (ha k) (P i) (h1 k hk) (hs k hk i hi) hj

end Average

end CircleLists.Ordered
