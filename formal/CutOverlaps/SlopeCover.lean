import CutOverlaps.RegularSystem

/-! A compact cover supplies a derivative bound on the whole
enlargement and a bound strictly below one near any invariant
compact set where the individual derivatives are small. -/

noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CutOverlaps.Components

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    {g : A → 𝕜 → 𝕜} {K : Set 𝕜}

theorem derivative_near {f : 𝕜 → 𝕜} {x d : 𝕜}
    (h : HasStrictDerivAt f d x) {r : ℝ} (small : ‖d‖ < r) :
    ∀ᶠ y in 𝓝 x, ‖deriv f y‖ ≤ r := by
  let t : ℝ≥0 := ⟨r,(norm_nonneg _).trans small.le⟩
  have lower : ‖d‖₊ < t := NNReal.coe_lt_coe.mp small
  obtain ⟨U,near,lip⟩ := h.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt t
    ((ContinuousLinearMap.nnnorm_toSpanSingleton (𝕜 := 𝕜) d).trans_lt lower)
  filter_upwards [eventually_eventually_nhds.mpr near] with y hy
  exact norm_deriv_le_of_lipschitzOn hy lip

variable [Fintype A] [Nonempty A]

theorem derivative_cover (cap : ℝ → Prop) (compact : IsCompact K) (live : K.Nonempty)
    (small : ∀ x ∈ K, ∀ a, ∃ r : ℝ, cap r ∧ ∀ᶠ y in 𝓝 x, ‖deriv (g a) y‖ ≤ r) :
    ∃ r : ℝ, cap r ∧ K ⊆ interior {y | ∀ a, ‖deriv (g a) y‖ ≤ r} := by
  let U (r : Subtype cap) := interior {y | ∀ a, ‖deriv (g a) y‖ ≤ r.val}
  have localBound (x) (hx : x ∈ K) : ∃ r, x ∈ U r := by
    choose t allowed good using small x hx
    obtain ⟨a,_,high⟩ := Finset.univ.exists_max_image t Finset.univ_nonempty
    refine ⟨⟨t a,allowed a⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact eventually_all.mpr fun b =>
      (good b).mono fun y e => e.trans (high b (Finset.mem_univ _))
  obtain ⟨x,hx⟩ := live
  haveI : Nonempty (Subtype cap) := ⟨(localBound x hx).choose⟩
  have mono : Monotone U := by
    intro s t st
    exact interior_mono fun _ h a => (h a).trans st
  obtain ⟨t,ht⟩ := compact.elim_directed_cover U (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr (localBound x hx))
    (fun s t => ⟨max s t,mono (le_max_left _ _),mono (le_max_right _ _)⟩)
  exact ⟨t,t.property,ht⟩

end CutOverlaps.Components
