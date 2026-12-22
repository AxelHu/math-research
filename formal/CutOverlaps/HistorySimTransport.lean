import CutOverlaps.HistorySimModel

/-! Compact containment of each image transports through the chart
on the corresponding compact set, without a prior bound on the domain. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open RealMultipliers
variable {A : Type*} {Ω : Set ℂ} {φ : A → ℂ → ℂ}

theorem transported {g : A → ℂ → ℂ} {h k : ℂ → ℂ} {U : Set ℂ}
    (F : OpenFamily Ω φ) (C : Chart Ω U h k)
    (eq : ∀ i, ∀ z ∈ Ω, g i (h z) = h (φ i z)) : OpenFamily U g := by
  have onto : h '' Ω = U := Subset.antisymm C.forward.image_subset
    (fun _ hy => ⟨_,C.backward hy,C.right hy⟩)
  have conn : IsConnected U := onto ▸ F.conn.image _ C.hol.continuousOn
  have act (i : A) (y : ℂ) (hy : y ∈ U) : g i y = h (φ i (k y)) := by
    simpa only [C.right hy] using eq i _ (C.backward hy)
  have compact (i : A) : IsCompact (closure (g i '' U)) ∧ closure (g i '' U) ⊆ U := by
    have K := (F.compact i).image_of_continuousOn
      (C.hol.continuousOn.mono (F.letter i).inner)
    have sub : g i '' U ⊆ h '' closure (φ i '' Ω) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,subset_closure (mem_image_of_mem _ (C.backward hz)),(act i z hz).symm⟩
    have incl := closure_minimal sub K.isClosed
    exact ⟨K.of_isClosed_subset isClosed_closure incl,
      incl.trans ((image_mono (F.letter i).inner).trans C.forward.image_subset)⟩
  refine ⟨C.target,conn,fun i => ?_,fun i => (compact i).1,?_⟩
  · have L := F.letter i
    refine ⟨fun _ hy => (compact i).2 (subset_closure (mem_image_of_mem _ hy)),?_,
      C.transport_hol L.hol L.maps (eq i),(compact i).2⟩
    intro y hy z hz e
    rw [act i y hy,act i z hz] at e
    exact C.right.injOn hy hz (L.inj (C.backward hy) (C.backward hz)
      (C.left.injOn (L.maps (C.backward hy)) (L.maps (C.backward hz)) e))
  intro z hz
  obtain ⟨i,ne⟩ := F.moves _ (C.backward hz)
  refine ⟨i,fun e => ne ?_⟩
  rw [act _ _ hz] at e
  exact C.left.injOn ((F.letter i).maps (C.backward hz)) (C.backward hz)
    (e.trans (C.right hz).symm)

end CutOverlaps.History.Sim
