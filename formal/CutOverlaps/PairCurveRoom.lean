import CutOverlaps.PairCurveSlice

/-! Instantiate the padded criterion on the enlarged domain used
for the first-return argument. The identity rechart is used only
because the suppression theorem explicitly reindexes the letters. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Model

variable {A : Type*} {Ω U V W : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)

theorem identity_chart (op : IsOpen U) : ConformalMap U id :=
  ⟨op,analyticOnNhd_id,fun _ _ => by simp,injOn_id _⟩

theorem id_letter (op : IsOpen U) (i : A) {z : ℂ} (hz : z ∈ U) :
    reindex U id f i z = f i z :=
  (identity_chart op).rechart_at _ hz

theorem id_word (near : Neighborhood W U f) (p : List A) {z : ℂ} (hz : z ∈ U) :
    word (reindex U id f) p z = word f p z :=
  (identity_chart near.outer).word_rechart (fun i => (near.letters i).maps) p hz

include m in
theorem padding [Finite A] (near : Neighborhood W U f) (zero : (0:ℂ) ∈ U)
    (compact : IsCompact V) (sub : U ⊆ V) (inside : V ⊆ Ω) :
    Nonempty (Padding U (reindex U id f)) := by
  obtain ⟨κ,pos,lower⟩ := uniform_lower (φ := f) compact ⟨_,sub zero⟩
    (fun i => (m.family.letter i).hol.mono inside)
    (fun i => (m.family.letter i).inj.mono inside)
    (fun i z hz => m.family.regular i z (inside hz)) m.ref
  obtain ⟨n,real⟩ := m.padded_real
  have ambient := sub.trans inside
  obtain ⟨j,moves⟩ := m.family.moves _ m.center
  refine ⟨⟨near.outer,near.connected,zero,m.bounded.subset ambient,?_,m.ref,m.ratio,
    m.size,?_,⟨j,?_⟩,κ,pos,?_,n,?_⟩⟩
  · intro i
    have h := (identity_chart near.outer).regular_rechart (near.letters i)
    rw [image_id] at h
    exact h
  · intro z hz
    rw [id_letter near.outer _ hz,m.linear z (ambient hz)]
  · rw [id_letter near.outer _ zero]
    exact moves
  · intro i x hx y hy
    rw [id_letter near.outer _ hx,id_letter near.outer _ hy]
    exact lower i x (sub hx) y (sub hy)
  intro w x hx
  rw [id_word near _ hx]
  exact real w x (ambient hx)

end CutOverlaps.Curve.Model