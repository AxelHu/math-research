import CutOverlaps.HistoryDirectWords
import DistinctPressure.DirectTogether

/-! Restriction to a test set with an interior point is faithful.
Thus the independent spans on the domain give the finite-jet
estimate on the same compact set used by all later reports. -/

noncomputable section
open Set Filter Topology RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Direct
open AnalyticField Sets

variable {A : Type*} {f : A → ℂ → ℂ} {Ω K I V : Set ℂ} {q x : ℂ}
    {w : List A} {n s d : ℕ} {F : OpenFamily Ω f} {D : ℝ} {i : A}


def readAt (sub : I ⊆ Ω) : AnalyticField Ω →ₗ[ℂ] (I → ℂ) where
  toFun v x := (fields Ω).read v ⟨x,sub x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readAt_injective (connected : IsPreconnected Ω) (sub : I ⊆ Ω)
    (room : 0 ∈ interior I) : Function.Injective (readAt sub) := by
  intro v w eq
  have agree : (fields Ω).f v =ᶠ[𝓝 0] (fields Ω).f w := by
    filter_upwards [mem_interior_iff_mem_nhds.mp room] with z hz
    have h := congrFun eq (⟨z,hz⟩ : I)
    change (fields Ω).read v ⟨z,sub hz⟩ = (fields Ω).read w ⟨z,sub hz⟩ at h
    rw [(fields Ω).agree,(fields Ω).agree] at h
    exact h
  have eqOn := ((fields Ω).analytic v).eqOn_of_preconnected_of_eventuallyEq
    ((fields Ω).analytic w) connected (sub (interior_subset room)) agree
  apply (fields Ω).faithful
  ext z
  rw [(fields Ω).agree,(fields Ω).agree]
  exact eqOn z.property

theorem span_free (C : Fin s → MarkerChart Ω) (d : ℕ)
    (inf : Ω.Infinite) (ind : iSupIndep (fun j => plane (C j) d)) :
    LinearIndependent ℂ (fun z : Fin s × Fin (d+1) => columns (C z.1) d z.2) := by
  apply (DistinctPressure.independent_frames_iff (K := ℂ) (V := AnalyticField Ω)
    (fun j => columns (C j) d)).mpr
  exact ⟨fun j => (frame (C j) d).independent inf,ind⟩

theorem read_column (C : Fin s → MarkerChart Ω) (d : ℕ) (sub : I ⊆ Ω) :
    markerField (fun j => restrict (C j) sub) (@Fin.val (d+1)) =
      (readAt sub) ∘ (fun z : Fin s × Fin (d+1) => columns (C z.1) d z.2) := by
  funext z x
  rfl

set_option maxHeartbeats 750000 in
theorem restricted (C : Fin s → MarkerChart Ω) (d : ℕ)
    (connected : IsPreconnected Ω) (inf : Ω.Infinite) (sub : I ⊆ Ω)
    (room : 0 ∈ interior I) (ind : iSupIndep (fun j => plane (C j) d)) :
    LinearIndependent ℂ (markerField (fun j => restrict (C j) sub) (@Fin.val (d+1))) := by
  have h₁ := span_free C d inf ind
  have h₃ := h₁.map_injOn (readAt sub) (readAt_injective connected sub room).injOn
  rw [read_column]
  exact h₃

end CutOverlaps.History.Direct
