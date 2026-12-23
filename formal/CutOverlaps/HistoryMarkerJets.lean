import CutOverlaps.HistoryMarkerPull
import CutOverlaps.HistoryMarkerPad

/-! Uniform jet recognition with actual, equal-length positive
words. No limiting chart appears in the hypotheses. -/

noncomputable section
open Set Filter Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Markers
open Line
local notation "seg" => Line.segment

variable {A : Type*} {f : A → ℝ → ℝ}
variable {s : ℕ}

theorem sum_free (d : ℕ) (C : Fin s → MarkerChart seg)
    (ind : iSupIndep (fun i => plane d (C i))) :
    LinearIndependent ℝ (markerField C (@Fin.val (d+1))) := by
  let u := fun z : Fin s × Fin (d+1) => columns d (C z.1) z.2
  have hi : LinearIndependent ℝ u :=
    (independent_frames_iff (fun i => columns d (C i))).mpr
      ⟨fun i => (frame d (C i)).independent (Icc_infinite zero_lt_one),ind⟩
  let F := AnalyticField.fields seg
  exact hi.map' F.read (LinearMap.ker_eq_bot.mpr F.faithful)

theorem recognize [Fintype A] (c : A → MarkerChart seg)
    (hm : ∀ i, MapsTo (c i).C seg seg) (h : MarkerChart seg)
    (moves : ∀ x ∈ seg, ∃ i, (c i).C x ≠ x)
    (lin : ∃ i a, a ≠ 0 ∧ |a| < 1 ∧ ∀ x ∈ seg, h.C ((c i).C x) = a * h.C x)
    (np : ¬ ∀ i, ProjectiveOn (h.C '' seg) (h.conjugate (fun k => (c k).C) i))
    (d s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ b : Fin s → Fin (n+1) → A,
      let C := fun i => wordChart h c hm n (b i)
      Function.Injective b ∧
      LinearIndependent ℝ (markerField C (@Fin.val (d+1))) ∧
      ∀ l : List (Fin s), l.Nodup → (∀ i, i ∈ l) →
        JetRecognition C (@Fin.val (d+1)) l := by
  let law : Linearization 0 1 (fun k => (c k).C) h :=
    ⟨zero_lt_one,hm,fun i _ hx => (c i).regular hx,lin,moves⟩
  obtain ⟨ht,hf⟩ := law.operator_conditions (pull c hm) np
  obtain ⟨i,a,nz,_,eq⟩ := lin
  have finite : FiniteDimensional ℝ (plane d h) :=
    FiniteDimensional.span_of_finite _ (finite_range (columns d h))
  filter_upwards [long _ ht hf finite (dilation c hm d h nz eq) s] with n hn
  obtain ⟨b,ind⟩ := hn
  let C := fun j => wordChart h c hm n (b j)
  have hi := sum_free d C (by
    simp only [C,word_plane]
    exact ind)
  refine ⟨b,?_,hi,fun l nd all =>
    marker_jet_recognition isCompact_Icc isPreconnected_Icc C _ l nd all hi⟩
  intro j k same
  have fields : markerField C (@Fin.val (d+1)) (j,0) =
      markerField C (@Fin.val (d+1)) (k,0) := by
    funext x
    simp only [markerField,C,same]
  exact congrArg Prod.fst (hi.injective fields)

end CutOverlaps.History.Markers
