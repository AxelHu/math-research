import DistinctPressure.StationaryInvariant
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Module MeasureTheory Filter

/-! Stationary subspaces on an arbitrary probability space. Only finite
intersection ranks need to be integrable. No finiteness of the support of
the random subspace is assumed. -/

namespace DistinctPressure

variable {K V ι Ω : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Real dimension of the intersection when the testing space is finite. -/
def intersectionRank (E L : Submodule K V) : ℝ :=
  finrank K (E ⊓ L : Submodule K V)

theorem intersectionRank_bot (W : Submodule K V) : intersectionRank ⊥ W = 0 := by
  unfold intersectionRank
  rw [bot_inf_eq, finrank_bot, Nat.cast_zero]

theorem intersectionRank_comap {T : V →ₗ[K] V} (ht : Function.Injective T)
    (E L : Submodule K V) :
    intersectionRank E (L.map T) = intersectionRank (E.comap T) L := by
  have h : (E.comap T ⊓ L).map T = E ⊓ L.map T := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨hy, y, hy', rfl⟩
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨hx, hy⟩, rfl⟩
  have hd := (Submodule.equivMapOfInjective T ht (E.comap T ⊓ L)).finrank_eq
  rw [h] at hd
  exact congrArg Nat.cast hd.symm

theorem intersectionRank_supermodular (E F W : Submodule K V)
    (hW : FiniteDimensional K W) :
    intersectionRank E W + intersectionRank F W ≤
      intersectionRank (E ⊓ F) W + intersectionRank (E ⊔ F) W := by
  have hEW : FiniteDimensional K (E ⊓ W : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hFW : FiniteDimensional K (F ⊓ W : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hsup : FiniteDimensional K ((E ⊔ F) ⊓ W : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hs : E ⊓ W ⊔ F ⊓ W ≤ (E ⊔ F) ⊓ W :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have hi : E ⊓ W ⊓ (F ⊓ W) = (E ⊓ F) ⊓ W := by
    simp [inf_comm, inf_left_comm]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (E ⊓ W) (F ⊓ W)
  rw [hi] at hdim
  have hle := Submodule.finrank_mono hs
  unfold intersectionRank
  norm_cast
  omega

variable [Fintype ι] [MeasurableSpace Ω]

/-- Stationarity is needed only for tests by finite dimensional intersections. -/
structure StationaryFamily (T : ι → V →ₗ[K] V) (p : ι → ℝ)
    (μ : Measure Ω) (L : Ω → Submodule K V) : Prop where
  finite : ∀ ω, FiniteDimensional K (L ω)
  bounded : ∃ d : ℕ, ∀ ω, finrank K (L ω) ≤ d
  integrable : ∀ E : Submodule K V, FiniteDimensional K E →
    Integrable (fun ω => intersectionRank E (L ω)) μ
  fixed : ∀ E : Submodule K V, FiniteDimensional K E →
    (∫ ω, intersectionRank E (L ω) ∂μ) =
      ∑ i, p i * ∫ ω, intersectionRank E ((L ω).map (T i)) ∂μ

/-- Every fixed finite dimensional subspace is avoided almost surely.
The exceptional set may depend on the test subspace. -/
theorem StationaryFamily.ae_disjoint
    {T : ι → V →ₗ[K] V} {p : ι → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → Submodule K V} (h : StationaryFamily T p μ L)
    (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (W : Submodule K V) (hW : FiniteDimensional K W) :
    ∀ᵐ ω ∂μ, Disjoint W (L ω) := by
  let g : Submodule K V → ℝ := fun E => ∫ ω, intersectionRank E (L ω) ∂μ
  have hzero : g ⊥ = 0 := by simp [g, intersectionRank_bot]
  obtain ⟨d, hd⟩ := h.bounded
  have hbound (E : Submodule K V) (hE : FiniteDimensional K E) : g E ≤ d := by
    have hle : ∀ ω, intersectionRank E (L ω) ≤ d := by
      intro ω
      have hω := h.finite ω
      unfold intersectionRank
      exact_mod_cast (Submodule.finrank_mono (show E ⊓ L ω ≤ L ω from inf_le_right)).trans
        (hd ω)
    exact (integral_mono (h.integrable E hE) (integrable_const (d : ℝ)) hle).trans_eq
      (by simp)
  have hmod (E F : Submodule K V) (hE : FiniteDimensional K E)
      (hF : FiniteDimensional K F) : g E + g F ≤ g (E ⊓ F) + g (E ⊔ F) := by
    have hi : FiniteDimensional K (E ⊓ F : Submodule K V) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have hs : FiniteDimensional K (E ⊔ F : Submodule K V) := inferInstance
    unfold g
    rw [← integral_add (h.integrable E hE) (h.integrable F hF),
      ← integral_add (h.integrable _ hi) (h.integrable _ hs)]
    exact integral_mono ((h.integrable E hE).add (h.integrable F hF))
      ((h.integrable _ hi).add (h.integrable _ hs))
      (fun ω => intersectionRank_supermodular E F _ (h.finite ω))
  have hstat (E : Submodule K V) (hE : FiniteDimensional K E) :
      g E = ∑ i, p i * g (E.comap (T i)) := by
    unfold g
    rw [h.fixed E hE]
    exact Finset.sum_congr rfl fun i _ => congrArg (p i * ·)
      (integral_congr_ae (Eventually.of_forall fun ω =>
        intersectionRank_comap (ht i) E (L ω)))
  have hu := stationary_supermodular_nonpos T ht hf p hp hp₁ g d hzero hbound hmod hstat W hW
  have hn : 0 ≤ fun ω => intersectionRank W (L ω) := fun _ => Nat.cast_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg hn (h.integrable W hW)).mp
    (hu.antisymm (integral_nonneg hn))
  filter_upwards [hz] with ω hω
  have hi : FiniteDimensional K (W ⊓ L ω : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  change (finrank K (W ⊓ L ω : Submodule K V) : ℝ) = 0 at hω
  exact_mod_cast hω

end DistinctPressure
