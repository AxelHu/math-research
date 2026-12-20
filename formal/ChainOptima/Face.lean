import ChainOptima.Interpolate

/-! Local finite determination on a coefficient simplex. Boundary
directions are handled by induction on faces after moving a fixed
distance from the chosen point. -/

noncomputable section
namespace ChainOptima

open MeasureTheory Filter Set Topology
open scoped Classical

variable {α ι : Type*} [MeasurableSpace α] [PartialOrder α] [Fintype ι]
    {L : ℝ} {S : Finset ι}

def UniformOn (μ : ι → Measure α) (L : ℝ) (E : Set (ι → ℝ)) : Prop :=
  ∃ F : Finset α, ∀ a ∈ E, Margin F L (average μ a)

theorem compact_margin (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (hL : 1 ≤ L)
    (hl : ∀ a ∈ face S, ∃ F : Finset α, ∀ᶠ b in 𝓝[face S] a, Margin F L (average μ b)) :
    UniformOn μ L (face S) := by
  refine (face_compact S).induction_on (p := UniformOn μ L) ?_ ?_ ?_ ?_
  · exact ⟨∅,fun _ hb => (Set.notMem_empty _ hb).elim⟩
  · rintro E D hs ⟨F,hF⟩
    exact ⟨F,fun _ hb => hF _ (hs hb)⟩
  · rintro E D ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨F ∪ G,?_⟩
    rintro b (hb|hb)
    · exact (hF b hb).enlarge hL Finset.subset_union_left
    exact (hG b hb).enlarge hL Finset.subset_union_right
  intro a ha
  obtain ⟨F,hF⟩ := hl a ha
  exact ⟨{b | Margin F L (average μ b)},hF,F,fun _ hb => hb⟩

variable [MeasurableSingletonClass α]

def FaceReduction (α : Type*) [MeasurableSpace α] [PartialOrder α]
    (L : ℝ) (S : Finset ι) : Prop :=
  ∀ μ : ι → Measure α, (∀ i, IsFiniteMeasure (μ i)) →
    (∀ a ∈ face S, AllFinite (average μ a)) → UniformOn μ L (face S)

theorem local_margin (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (ih : ∀ T ⊂ S, FaceReduction α L T) (hL : 1 < L)
    (h : ∀ a ∈ face S, AllFinite (average μ a)) (a : ι → ℝ) (ha : a ∈ face S) :
    ∃ F : Finset α, ∀ᶠ b in 𝓝[face S] a, Margin F L (average μ b) := by
  obtain ⟨E,hE⟩ := (margin_iff _ hL).mpr (h a ha)
  obtain ⟨e,he⟩ := (gap_criterion _).mpr (h a ha)
  let M := ∑ i, (μ i).real univ
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  obtain ⟨δ,hδ,hd,hs⟩ := admissible_length he.pos hm
  have hd' : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,hd⟩
  let ν := fun i => blend (average μ a) (μ i) δ
  have step (i : ι) : ∃ F : Finset α, i ∈ S → ∀ c ∈ face (S.erase i),
      Margin F L (average ν c) := by
    by_cases hi : i ∈ S
    · have hh : ∀ c ∈ face (S.erase i), AllFinite (average ν c) := by
        intro c hc
        unfold ν
        rw [average_shift μ _ hc hd',← average_segment μ ha (face_erase hc) hd']
        exact h _ (face_segment ha (face_erase hc) hd')
      obtain ⟨F,hF⟩ := ih _ (Finset.erase_ssubset hi) ν (fun i => by unfold ν; infer_instance) hh
      exact ⟨F,fun _ => hF⟩
    exact ⟨∅,fun ht => (hi ht).elim⟩
  choose G hG using step
  let F := E ∪ S.biUnion G
  have h0 := hE.enlarge hL.le (show E ⊆ F from Finset.subset_union_left)
  refine ⟨F,?_⟩
  filter_upwards [face_near a S hδ] with b hb
  by_cases heq : b = a
  · exact heq.symm ▸ h0
  obtain ⟨i,hi,c,hc,t,ht,ht',rfl⟩ := boundary_direction ha hb.1 heq hb.2
  have h1 := hG i hi c hc
  unfold ν at h1
  rw [average_shift μ _ hc hd'] at h1
  have hi' : G i ⊆ F := (Finset.subset_biUnion_of_mem G hi).trans Finset.subset_union_right
  have hh := (mul_le_mul_of_nonneg_left (average_upper μ hc) hδ.le).trans hs
  rw [average_segment μ ha (face_erase hc) ⟨ht.le,ht'.le.trans hd⟩]
  exact Margin.interpolate he hδ hd hh h0 (h1.enlarge hL.le hi') ⟨ht.le,ht'.le⟩

theorem face_reduction (α : Type*) [MeasurableSpace α] [MeasurableSingletonClass α]
    [PartialOrder α] (S : Finset ι) (hL : 1 < L) : FaceReduction α L S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro μ hμ h
    exact compact_margin μ hL.le (local_margin μ ih hL h)

end ChainOptima
