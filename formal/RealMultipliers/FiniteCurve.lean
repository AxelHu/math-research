import RealMultipliers.Intervals

/-! The line can be chosen in the Koenigs coordinate of any positive word.
Only the finiteness statement uses the finiteness of the family. -/
noncomputable section
open Filter Set Topology Function

namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : ℂ → ℂ} {p : ℂ}

def core (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Set ℂ :=
  ⋃ i, closure (φ i '' Ω)

def FiniteLineCurve (Ω : Set ℂ) (T : Set (ℂ → ℂ)) (h : ℂ → ℂ) : Prop :=
  ∃ (Γ : Set ℂ) (d : ℂ) (E : Set ℝ), Γ.Nonempty ∧ Γ ⊆ Ω ∧
    IsOpen (Ω \ Γ) ∧ RegularCurve Γ ∧ (∀ g ∈ T, MapsTo g Γ Γ) ∧ d ≠ 0 ∧
    FiniteIntervals E ∧ h '' Γ = point d '' E

namespace Family
variable (F : Family Ω φ)
include F

theorem core_compact [Finite ι] : IsCompact (core Ω φ) :=
  isCompact_iUnion fun i => (F.letter i).compact F.domain

theorem core_subset : core Ω φ ⊆ Ω :=
  iUnion_subset fun i => (F.letter i).inner

theorem maps_core {g : ℂ → ℂ} (hg : g ∈ products φ) : MapsTo g Ω (core Ω φ) := by
  obtain ⟨w, hw, rfl⟩ := hg
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w =>
    exact fun _ hz => mem_iUnion.mpr
      ⟨i, subset_closure (mem_image_of_mem _ (F.maps w hz))⟩

theorem normalized_at (R : AllReal Ω φ) (hf : f ∈ products φ) (hp : p ∈ Ω) (hfix : f p = p) :
    Normalized (koenigs f p '' Ω) (transported Ω (products φ) (koenigs f p))
      (deriv f p).re := by
  have A := (F.product hf).attracting F.domain hp hfix
  have C := A.chart
  have he : ((deriv f p).re : ℂ) = deriv f p := by
    obtain ⟨w, hw, rfl⟩ := hf
    exact ofReal_re_of_im (R w hw p hp hfix)
  have hne := A.ne
  refine ⟨C.transport_system (F.system R) F.compact_images, A.value ▸ C.forward hp,
    fun e => hne (he.symm.trans (by simp [e])), ?_, ?_, ?_⟩
  · rw [← Complex.norm_real, he]
    exact A.small
  · refine ⟨_, C.representative hf, fun y hy => ?_⟩
    rw [comp_apply, comp_apply, A.intertwines (C.backward hy), C.right hy, he]
  · obtain ⟨i, hi⟩ := F.moves p hp
    refine ⟨_, C.representative (generator_subset (mem_range_self i)), ?_⟩
    rw [← A.value, comp_apply, comp_apply, C.left hp]
    exact fun e => hi (C.left.injOn ((F.letter i).maps hp) hp e)

/-- The additional assertion of Theorem 1 for any prescribed positive word. -/
theorem finite_curve [Finite ι] (R : AllReal Ω φ)
    (nohom : ¬ConjugateHomothetic Ω (range φ))
    (hf : f ∈ products φ) (hp : p ∈ Ω) (hfix : f p = p) :
    FiniteLineCurve Ω (range φ) (koenigs f p) := by
  let h := koenigs f p
  let U := h '' Ω
  let S := transported Ω (products φ) h
  have A := (F.product hf).attracting F.domain hp hfix
  have C := A.chart
  have H : Normalized U S (deriv f p).re := F.normalized_at R hf hp hfix
  obtain ha | ⟨d, hd, line⟩ := H.affine_or_line
  · exfalso
    apply nohom
    refine ⟨h, A.analytic, A.injective, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, b, he⟩ := ha _ (C.representative (generator_subset (mem_range_self i)))
    exact ⟨c, hc, b, fun z hz => by simpa only [comp_apply, C.left hz] using he _ (C.forward hz)⟩
  let E := selected U S d
  let Γ := Ω ∩ h ⁻¹' (point d '' E)
  have ho : orbit S ⊆ h '' core Ω φ := by
    rintro _ ⟨G, ⟨g, hg, he⟩, rfl⟩
    refine ⟨g p, F.maps_core hg hp, ?_⟩
    simpa only [h, A.value] using (he p hp).symm
  have hfin := H.finite_intervals ((F.product hf).bounded_chart F.domain hp hfix) hd line
    (F.core_compact.image_of_continuousOn (A.analytic.continuousOn.mono F.core_subset))
    (image_mono F.core_subset) ho
  refine ⟨Γ, d, E, ?_, inter_subset_left, C.relatively_closed hd S, C.regular hd S,
    ?_, hd, hfin, ?_⟩
  · exact ⟨p, hp, coord d 0, H.orbit_param hd line H.zero_mem,
      (point_coord hd (line _ H.zero_mem)).trans A.value.symm⟩
  · rintro _ ⟨i, rfl⟩ z hz
    have hg : φ i ∈ products φ := generator_subset (mem_range_self i)
    have hm := H.maps_selected hd line (C.representative hg) hz.2
    refine ⟨(F.letter i).maps hz.1, ?_⟩
    simpa only [h, mem_preimage, comp_apply, C.left hz.1] using hm
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    · rintro _ ⟨t, ht, rfl⟩
      have hu : point d t ∈ U := selected_subset ht
      exact ⟨_, ⟨C.backward hu, t, ht, (C.right hu).symm⟩, C.right hu⟩

end Family
end RealMultipliers
