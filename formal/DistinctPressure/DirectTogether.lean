import DistinctPressure.DirectFrame
import DistinctPressure.StationaryBernoulli
import Mathlib.LinearAlgebra.DFinsupp

/-! Independence for whole frames and for equal-length finite approximants. -/

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

namespace DistinctPressure

section Algebra

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem independent_frames_iff [Fintype I] [Fintype J] (F : I → J → V) :
    LinearIndependent K (fun z : I × J => F z.1 z.2) ↔
      (∀ i, LinearIndependent K (F i)) ∧
      iSupIndep (fun i => Submodule.span K (range (F i))) := by
  constructor
  · intro h
    constructor
    · intro i
      exact h.comp (fun j => (i, j)) (fun _ _ h => congrArg Prod.snd h)
    · rw [iSupIndep_def]
      intro i
      have hd : Disjoint {z : I × J | z.1 = i} {z : I × J | z.1 ≠ i} :=
        Set.disjoint_left.mpr fun _ he hn => hn he
      apply (h.disjoint_span_image hd).mono
      · apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨(i,j), rfl, rfl⟩
      · refine iSup_le fun k => iSup_le fun hki => Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨(k,j), hki, rfl⟩
  · rintro ⟨hl, hs⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg z
    rw [Fintype.sum_prod_type] at hg
    have hm (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
        ∑ j, g (i,j) • F i j ∈ Submodule.span K (range (F i)) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        (mem_range_self _))
    have hz := (iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero _).mp hs
      Finset.univ (fun i => ∑ j, g (i,j) • F i j) hm hg z.1 (Finset.mem_univ _)
    exact (Fintype.linearIndependent_iff.mp (hl z.1)) (fun j => g (z.1,j)) hz z.2

end Algebra

variable {V ι J Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [Fintype J] [Nonempty J] [MeasurableSpace Ω]

/-- The paths can be chosen once, before the common approximation scale.
This is stronger than choosing the markers one at a time at unrelated lengths. -/
theorem StationaryFamily.eventually_independent_frames
    {T : ι → V →ₗ[ℝ] V} {p : ι → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → J → V}
    (h : StationaryFamily T p μ (fun ω => Submodule.span ℝ (range (F ω))))
    (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (hl : ∀ᵐ ω ∂μ, LinearIndependent ℝ (F ω))
    (B : ℕ → Ω → J → V)
    (hlim : ∀ ω, Tendsto (fun n => B n ω) atTop (𝓝 (F ω))) (s : ℕ) :
    ∃ a : Fin s → Ω, Function.Injective a ∧
      ∀ᶠ n in atTop, LinearIndependent ℝ (fun z : Fin s × J => B n (a z.1) z.2) := by
  obtain ⟨a, ha, hl', hd⟩ := h.exists_independent_markers ht hf hp hp₁ F
    (hl.mono fun ω hω => ⟨F ω, subset_closure (mem_range_self _), hω, rfl⟩) s
  have hi : LinearIndependent ℝ (fun z : Fin s × J => F (a z.1) z.2) :=
    (independent_frames_iff _).mpr ⟨hl', hd⟩
  have hc : Tendsto (fun n => fun z : Fin s × J => B n (a z.1) z.2) atTop
      (𝓝 (fun z : Fin s × J => F (a z.1) z.2)) :=
    tendsto_pi_nhds.mpr fun z => tendsto_pi_nhds.mp (hlim (a z.1)) z.2
  exact ⟨a, ha, hc.eventually hi.eventually⟩

end DistinctPressure
