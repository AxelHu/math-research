import CutOverlaps.StoppedEvent

/-! A deterministic expectation estimate complements the pathwise
bound. No choice of conditional probabilities on a null atom
is involved. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations
open Phase

variable {A : Type*} [MeasurableSpace A] {p : Process A} {E : Set (Path A)}

theorem mean_count (p : Process A) (b D : ℕ) (mE : MeasurableSet E) :
    Integrable (fun x => (D:ℝ) * ∑ i ∈ Finset.range b, bit E (shift i x)) p.law ∧
    (∫ x, (D:ℝ) * ∑ i ∈ Finset.range b, bit E (shift i x) ∂p.law) =
      D * (b:ℝ) * p.law.real E := by
  have pres (i : ℕ) : MeasurePreserving (shift i) p.law p.law :=
    ⟨measurable_shift _,p.stationary _⟩
  have it (i : ℕ) (_ : i ∈ Finset.range b) : Integrable (fun x => bit E (shift i x)) p.law :=
    (pres i).integrable_comp_of_integrable (bit_integrable _ mE)
  refine ⟨(integrable_finset_sum _ it).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ it]
  simp only [mean_preserved (pres _) (bit_integrable p.law mE),bit_mean p.law mE,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {Z : Set 𝕜} {a b D : ℕ} {κ β : ℝ}

theorem mean_failures (mE : MeasurableSet E)
    (supply : ∀ x : Path A, ∀ i : ℕ, shift i x ∉ E → p.good a κ (block 0 i x))
    (slow : ∀ x : Path A, Drop (scale g Z x) D) (pos : 0 ≤ β)
    (U : Finset ℕ) (start : ∀ x : Path A, ∀ u ∈ U, β*period u < scale g Z x 0)
    (window : ∀ x : Path A, ∀ u ∈ U, scale g Z x b ≤ β*period u) :
    (∫ x, ((failures p a κ (scale g Z x) β U x).card:ℝ) ∂p.law) ≤
      D * ((b+1:ℕ):ℝ) * p.law.real E := by
  obtain ⟨it,eq⟩ := mean_count p (b+1) D mE
  rw [←eq]
  refine integral_mono ((failed_depends p a κ U window).integrable p.law) it ?_
  exact fun x => (failed_le p a κ U (start x) (window x) x).trans
    (stop_cost supply (slow x) pos b U x)

end CutOverlaps.Continuations
