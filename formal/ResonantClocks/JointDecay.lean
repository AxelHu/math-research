import ResonantClocks.LocalDecay

/-! Uniformity on compact sets in joint parameter-source space. The
sets need not be products and the parameter may affect the level
function nonlinearly. -/
noncomputable section
namespace ResonantClocks.Joint
open MeasureTheory Topology Filter Real Sublevel

variable {X P : Type*} [MeasurableSpace X] {μ : Measure X} {f : P × X → ℝ}

def Decays (μ : Measure X) (f : P × X → ℝ) (U : Set (P × X)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ p,
    μ.real {x | (p,x) ∈ U ∧ ‖f (p,x)‖ ≤ exp (-t)} ≤ exp (-(c*t))

theorem nonzero [TopologicalSpace P] [TopologicalSpace X] {z : P × X}
    (hc : ContinuousAt f z) (hne : f z ≠ 0) :
    ∃ U ∈ 𝓝 z, Decays μ f U := by
  let a := ‖f z‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hne)
  have hu : ∀ᶠ w in 𝓝 z, a < ‖f w‖ :=
    continuousAt_const.eventually_lt hc.norm (half_lt_self (norm_pos_iff.mpr hne))
  refine ⟨{w | a < ‖f w‖},hu,1,one_pos,?_⟩
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const ha] with t ht
  intro p
  have hh : {y | a < ‖f (p,y)‖ ∧ ‖f (p,y)‖ ≤ exp (-t)} = ∅ := by
    ext y
    exact iff_of_false (fun h => (h.1.trans_le h.2).asymm ht) id
  change μ.real {y | a < ‖f (p,y)‖ ∧ ‖f (p,y)‖ ≤ exp (-t)} ≤ _
  rw [hh,measureReal_empty]
  exact (exp_pos _).le

variable [IsFiniteMeasure μ]

theorem Decays.union {U V : Set (P × X)} (h : Decays μ f U) (g : Decays μ f V) :
    Decays μ f (U ∪ V) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  obtain ⟨c,hc,hc'⟩ := add_decay ha hb
  refine ⟨c,hc,?_⟩
  filter_upwards [h,g,hc'] with t ht gt ht'
  intro p
  refine le_trans ?_ ((add_le_add (ht p) (gt p)).trans ht')
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono (fun _ hx => hx.1.elim (fun hu => Or.inl ⟨hu,hx.2⟩)
    (fun hv => Or.inr ⟨hv,hx.2⟩))

theorem compact_decay [TopologicalSpace P] [TopologicalSpace X] {K : Set (P × X)}
    (hK : IsCompact K) (h : ∀ z ∈ K, ∃ U ∈ 𝓝 z, Decays μ f U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ Decays μ f V := by
  classical
  choose U hU h' using h
  obtain ⟨s,hs⟩ := hK.elim_nhds_subcover' (fun z hz => interior (U z hz))
    (fun z hz => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hU z hz)))
  have hd (t : Finset K) : Decays μ f (⋃ i ∈ t, U i i.2) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨1,one_pos,Eventually.of_forall fun t p => ?_⟩
      simp [(exp_pos _).le]
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h' i i.2).union ih
  obtain ⟨c,hc,hdec⟩ := hd s
  refine ⟨_,isOpen_biUnion (fun _ _ => isOpen_interior),hs,c,hc,?_⟩
  filter_upwards [hdec] with t ht
  intro p
  apply le_trans _ (ht p)
  refine measureReal_mono ?_
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset hu⟩,hx'⟩

end ResonantClocks.Joint
