import ExposureLength.PairSwap

/-! The product laws by formula length. No assumption on
nonzero factors is needed in the stability equivalence. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem drift_iff (hk : ConeHyp K) (hs : Submodule.span ℝ K = ⊤) :
    drift K ↔ ¬polyhedral K :=
  ⟨fun hd hp => poly_no_drift hp hd,nonpoly_drift hk hs⟩

theorem escape_iff (hk : ConeHyp K) (hs : Submodule.span ℝ K = ⊤) :
    escape K ↔ ¬polyhedral K :=
  ⟨fun he hp => no_drift_no_escape (poly_no_drift hp) he,nonpoly_escape hk hs⟩

theorem product_domination (hk : ConeHyp K) (hl : ConeHyp L)
    (hs : Submodule.span ℝ K = ⊤) (ht : Submodule.span ℝ L = ⊤)
    (hK : ∃ x ∈ K, x ≠ 0) (hL : ∃ y ∈ L, y ≠ 0) :
    DominationFor (K ×ˢ L) (Fin (m+1)) ↔
      DominationFor K (Fin (m+1)) ∧ DominationFor L (Fin (m+1)) ∧
      (m = 0 ∨ polyhedral K ∧ polyhedral L) := by
  constructor
  · intro hd
    obtain ⟨h1,h2⟩ := domination_factors hk hl hd
    refine ⟨h1,h2,?_⟩
    by_cases hm : m = 0
    · exact Or.inl hm
    have hm' : 2 ≤ m+1 := by omega
    refine Or.inr ⟨?_,?_⟩
    · by_contra hn
      exact drift_two hl hk hL (nonpoly_drift hk hs hn) hm' (flip_domination hd)
    by_contra hn
    exact drift_two hk hl hK (nonpoly_drift hl ht hn) hm' hd
  rintro ⟨h1,h2,h0|⟨h3,h4⟩⟩
  · subst m
    exact (domination_one hk hl).mpr ⟨h1,h2⟩
  exact poly_domination (poly_product h3 h4)

theorem product_stability (hk : ConeHyp K) (hl : ConeHyp L)
    (hs : Submodule.span ℝ K = ⊤) (ht : Submodule.span ℝ L = ⊤) :
    StableFor (K ×ˢ L) (Fin (m+1)) ↔
      StableFor K (Fin (m+1)) ∧ StableFor L (Fin (m+1)) ∧
      (m ≤ 1 ∨ polyhedral K ∨ polyhedral L) := by
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := stable_factors hk hl h
    refine ⟨h1,h2,?_⟩
    by_contra! hn
    exact escape_three hk hl (nonpoly_escape hk hs hn.2.1) (nonpoly_drift hl ht hn.2.2)
      (show 3 ≤ m+1 by omega) h
  rintro ⟨h1,h2,hm|h3|h4⟩
  · exact (stable_small hk hl hm).mpr ⟨h1,h2⟩
  · have hd := poly_no_drift h3
    exact flip_stable hl hk ((stable_project hl hk hd (no_drift_no_escape hd)).mpr h2)
  have hd := poly_no_drift h4
  exact (stable_project hk hl hd (no_drift_no_escape hd)).mpr h1

end TangentChains.Pair
