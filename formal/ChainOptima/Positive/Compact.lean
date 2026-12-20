import ChainOptima.Positive.Scale
import ChainOptima.Positive.Anchored
import ChainOptima.Positive.Uniform

/-! Cover the compact section of a single linearity region on the
parameter sphere. The normalization uses the parameter norm and
therefore works even if different parameters give the same law. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical Topology

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α) {g : E →ₗ[ℝ] ℝ}

theorem closed_region (hcl : IsClosed C.cone) (hg : C.upper g) :
    IsClosed (C.region g) := by
  have he : C.region g = C.cone ∩ ⋂ T : {T : Finset α // LinearSet T},
      {p | g p ≤ C.cost T p} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1,Set.mem_iInter.mpr (fun T =>
        hp.2.symm.trans_le (C.cost_upper T.2 _ hp.1))⟩
    rintro ⟨hp,he⟩
    obtain ⟨T,ht⟩ := C.attained hp
    refine ⟨hp,le_antisymm (hg p hp) ?_⟩
    rw [← ((C.best_iff hp).mp ht).2]
    exact Set.mem_iInter.mp he ⟨T,ht.1⟩
  rw [he]
  exact hcl.inter (isClosed_iInter (fun T =>
    isClosed_le g.continuous_of_finiteDimensional (C.cost T).continuous_of_finiteDimensional))

variable [MeasurableSingletonClass α]

theorem bounded_compact (hd : finrank ℝ E ≤ 3) (hg : C.upper g) {K : Set E}
    (hk : IsCompact K) (hs : K ⊆ C.region g) (hz : (0:E) ∉ K) :
    C.boundedCores K := by
  have hloc (p : K) : ∃ U ∈ 𝓝 (p : E), ∃ F : Finset α, ∀ q ∈ K, q ∈ U →
      ∀ T, BestChain (C.law q) T → positiveCore (atom (C.law q)) T ⊆ F := by
    have hp := hs p.2
    obtain ⟨F,hf⟩ := C.anchored hd hg hp (fun he => hz (he ▸ p.2))
    obtain ⟨U,hu,hm⟩ := C.near hp.1
    exact ⟨U,hu,F,fun q hq hqu T ht =>
      hf q (hs hq) T (hm q (hs hq).1 hqu T ht) ht⟩
  choose U hu F hf using hloc
  obtain ⟨A,ha⟩ := hk.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩) (fun x hx => hu ⟨x,hx⟩)
  refine ⟨A.biUnion F,fun q hq T ht x hx => ?_⟩
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (ha hq)
  obtain ⟨hp,hU⟩ := Set.mem_iUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨p,hp,hf p q hq hU T ht hx⟩

theorem bounded_region (hd : finrank ℝ E ≤ 3) (hcl : IsClosed C.cone)
    (hg : C.upper g) : C.boundedCores (C.region g) := by
  let K := Metric.sphere (0:E) 1 ∩ C.region g
  have hk : IsCompact K := (isCompact_sphere (0:E) 1).inter_right (C.closed_region hcl hg)
  have hz : (0:E) ∉ K := fun he => by simpa [Metric.mem_sphere] using he.1
  obtain ⟨F,hf⟩ := C.bounded_compact hd hg hk Set.inter_subset_right hz
  refine ⟨F,fun p hp T ht => ?_⟩
  by_cases hp0 : p = 0
  · rw [hp0,C.zero_core]
    exact Finset.empty_subset _
  have hpos := norm_pos_iff.mpr hp0
  have hq : ‖p‖⁻¹ • p ∈ K := by
    refine ⟨?_,C.scale_region (inv_pos.mpr hpos).le hp⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  have hh := hf _ hq T (C.scale_best (inv_pos.mpr hpos).le hp.1 ht)
  rw [C.scale_core (inv_pos.mpr hpos) hp.1] at hh
  exact hh

theorem formula_cores (hd : finrank ℝ E ≤ 3) (hcl : IsClosed C.cone)
    {ι : Type*} [Finite ι] {l : ι → E →ₗ[ℝ] ℝ} (hl : C.formula l) :
    C.boundedCores C.cone := by
  letI := Fintype.ofFinite ι
  choose F hf using (fun i => C.bounded_region hd hcl (hl.1 i))
  refine ⟨Finset.univ.biUnion F,?_⟩
  intro p hp T ht x hx
  obtain ⟨i,hi⟩ := hl.2 p hp
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf i p ⟨hp,hi⟩ T ht hx⟩

end ChainOptima.Positive.Family
