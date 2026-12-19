import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Compact parameter frames. It suffices to test frames having
the smallest admissible dimension. We can then make one choice in
each larger subspace before looking at any source cylinder. -/
noncomputable section
namespace MovingExceptions.Motion
open Module Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def frames (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) :
    Set (Fin m → E) := {u | Orthonormal ℝ u}

theorem compact_frames (m : ℕ) : IsCompact (frames E m) := by
  letI := FiniteDimensional.proper_real E
  have he : frames E m = ⋂ i, ⋂ j, {u : Fin m → E | inner ℝ (u i) (u j) =
      if i = j then (1 : ℝ) else 0} := by
    ext u
    simp only [frames, mem_setOf_eq, mem_iInter, orthonormal_iff_ite]
  have hc : IsClosed (frames E m) := by
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (𝕜:=ℝ) (continuous_apply j)) continuous_const
  refine (isCompact_univ_pi (fun _ : Fin m => isCompact_sphere (0:E) 1)).of_isClosed_subset hc ?_
  intro u hu i _
  simpa using (show Orthonormal ℝ u from hu).1 i

omit [FiniteDimensional ℝ E] in
theorem dim_frame {m : ℕ} {u : Fin m → E} (hu : u ∈ frames E m) :
    finrank ℝ (Submodule.span ℝ (range u)) = m := by
  simpa using finrank_span_eq_card (show Orthonormal ℝ u from hu).linearIndependent

theorem choose_frames (m : ℕ) :
    ∃ u : Submodule ℝ E → Fin m → E, (∀ J i, u J i ∈ J ∧ ‖u J i‖ ≤ 1) ∧
      ∀ J : Submodule ℝ E, m ≤ finrank ℝ J → u J ∈ frames E m := by
  classical
  suffices ∀ J : Submodule ℝ E, ∃ v : Fin m → E, (∀ i, v i ∈ J ∧ ‖v i‖ ≤ 1) ∧
      (m ≤ finrank ℝ J → v ∈ frames E m) by
    choose u hu h using this
    exact ⟨u,hu,h⟩
  intro J
  by_cases hm : m ≤ finrank ℝ J
  · let v := (stdOrthonormalBasis ℝ J) ∘ (Fin.castLEEmb hm)
    have hv : Orthonormal ℝ v := (stdOrthonormalBasis ℝ J).orthonormal.comp _
      (Fin.castLEEmb hm).injective
    refine ⟨fun i => v i, fun i => ⟨(v i).2, (hv.1 i).le⟩, fun _ => ?_⟩
    apply orthonormal_iff_ite.mpr
    exact orthonormal_iff_ite.mp hv
  · exact ⟨fun _ => 0,fun _ => ⟨J.zero_mem, by simp⟩,fun h => (hm h).elim⟩

end MovingExceptions.Motion
