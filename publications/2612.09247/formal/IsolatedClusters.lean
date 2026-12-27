import IsolatedClusters.Shelves
import IsolatedClusters.Space
import IsolatedClusters.Plane
import IsolatedClusters.Derivative
import IsolatedClusters.Parameter
import IsolatedClusters.Inverses
import LowdimSources.Staircase
import LowdimSources.PowerCrust
import LowdimSources.SparseMarkers

/-!
# Isolated clusters and the lower dimension

Each conclusion refers to the same explicit maps and the same compact
invariant set throughout. The three frozen reader statements are also
imported for direct comparison. The critical estimates in the first
library are not used to prove any of the three results.
-/

noncomputable section

namespace IsolatedClusters

def lowerDimension {E : Type*} (K : Set E) (d : E → E → ℝ) : ℝ :=
  sSup (lowerExponents K d)

def lowerSpectrum {E : Type*} (K : Set E) (d : E → E → ℝ) (θ : ℝ) : ℝ :=
  sSup (spectrumExponents K d θ)

def quasiLowerDimension {E : Type*} (K : Set E) (d : E → E → ℝ) : ℝ :=
  sSup (quasiExponents K d)

section
open SparseMarkers

/-- Four real-analytic contractions of the plane. -/
theorem planar :
    Irrational (ξ 0) ∧ maps.ncard = 4 ∧ IsCompact K ∧ K.Nontrivial ∧ K = cover K ∧
    (∀ S : Set E, IsCompact S → S.Nonempty → S = cover S → S = K) ∧
    maps.Pairwise (fun f g => Disjoint (f '' K) (g '' K)) ∧
    (∀ f ∈ maps, Function.Surjective f ∧ (∀ x, AnalyticAt ℝ f x) ∧
      ContDiff ℝ 1 f ∧
      (∀ x y v, eu (fderiv ℝ f x v) (fderiv ℝ f y v) ≤ 3 * γ * eu x y * eu v 0) ∧
      (∀ x y, eu x y ≤ 2 ^ 61 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4) ∧
      ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        ∀ z, AnalyticAt ℝ g z) ∧
    Windows K eu Prod.fst ∧ (¬ Uniform K eu) ∧ lowerDimension K eu = 0 := by
  refine ⟨Plane.irrational_parameter, Plane.alphabet, K_compact, K_nontrivial,
    K_invariant, K_unique, K_strong, ?_, Plane.windows, Plane.conclusions.1, ?_⟩
  · intro f hf
    obtain ⟨hs, ha, hd⟩ := global_bounds f hf
    obtain ⟨hc, hl⟩ := Plane.global_derivative f hf
    refine ⟨hs, ha, hc, hl, hd, ?_⟩
    simp only [maps, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨_, Plane.inverseA 0⟩
    · exact ⟨_, Plane.inverseA 1⟩
    · exact ⟨_, Plane.inverseB r⟩
    · exact ⟨_, Plane.inverseB (1 / 2)⟩
  · rw [lowerDimension, Plane.conclusions.2, csSup_singleton]

end

section
open PowerCrust

/-- The two-letter construction in three dimensions. -/
theorem spatial :
    IsCompact K ∧ K.Nontrivial ∧ K = F '' K ∪ G '' K ∧
    (∀ S : Set E, IsCompact S → S.Nonempty → S = F '' S ∪ G '' S → S = K) ∧
    Disjoint (F '' K) (G '' K) ∧
    (∀ f ∈ ({F, G} : Set (E → E)), Function.Surjective f ∧
      (∀ x, AnalyticAt ℝ f x) ∧
      (∀ x y, eu x y ≤ 131072 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4) ∧
      ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        ∀ z, AnalyticAt ℝ g z) ∧
    Windows K eu Prod.fst ∧ (¬ Uniform K eu) ∧ lowerDimension K eu = 0 := by
  refine ⟨K_compact, K_nontrivial, K_invariant, K_unique, K_strong, ?_,
    Space.windows, Space.conclusions.1, ?_⟩
  · intro f hf
    obtain ⟨hs, ha, hd⟩ := global_bounds f hf
    refine ⟨hs, ha, hd, ?_⟩
    have h : f = F ∨ f = G := hf
    rcases h with rfl | rfl
    · exact ⟨_, Space.inverseF⟩
    · exact ⟨_, Space.inverseG⟩
  · rw [lowerDimension, Space.conclusions.2, csSup_singleton]

end

section
open Staircase

/-- The two-letter planar construction with constant derivatives on the attractor. -/
theorem finite_regularity :
    IsCompact K ∧ K.Nontrivial ∧ K = F '' K ∪ G '' K ∧
    (∀ S : Set E, IsCompact S → S.Nonempty → S = F '' S ∪ G '' S → S = K) ∧
    Disjoint (F '' K) (G '' K) ∧ Function.Surjective F ∧ Function.Surjective G ∧
    (∀ f ∈ ({F, G} : Set (E → E)), ContDiff ℝ 1 f ∧ LipschitzWith 1 (fderiv ℝ f) ∧
      (∀ x y, eu x y ≤ 16384 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4) ∧
      ∀ x y v, eu (fderiv ℝ f x v) (fderiv ℝ f y v) ≤ 2 * eu x y * eu v 0) ∧
    (∀ z ∈ K, ∀ v : E, fderiv ℝ F z v = (r * v.1, b * v.2) ∧
      fderiv ℝ G z v = (b * v.1, r * v.2)) ∧
    Windows K eu Prod.fst ∧ (¬ Uniform K eu) ∧ lowerDimension K eu = 0 ∧
    quasiLowerDimension K eu = 0 ∧
    ∀ θ : ℝ, 3 / 4 ≤ θ → θ < 1 → lowerSpectrum K eu θ = 0 := by
  obtain ⟨hu, hl, hq, hs⟩ := Shelves.conclusions
  refine ⟨K_compact, K_nontrivial, K_invariant, K_unique, K_strong, onto.1, onto.2,
    regular_maps, diagonal, Shelves.windows, hu, ?_, ?_, ?_⟩
  · rw [lowerDimension, hl, csSup_singleton]
  · rw [quasiLowerDimension, hq, csSup_singleton]
  · intro θ lo hi
    rw [lowerSpectrum, hs θ lo hi, csSup_singleton]

end

end IsolatedClusters
