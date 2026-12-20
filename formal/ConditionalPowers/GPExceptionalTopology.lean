import ConditionalPowers.GPSharpness

/-! Both actual exceptional loci are Gδ sets. They need not be
identified with the explicit recurrent family, or with each other. -/

noncomputable section
namespace ConditionalPowers.GPExceptionalTopology
open Set Function MeasureTheory GaussianPins Filter Topology
open scoped ENNReal
open OriginalSharpGP

def thin : Set Circle := {v | volume (N v) = 0}
def singular : Set Circle := {v | sigma v ⟂ₘ volume}

theorem recurrence : GPSharpness.dark ⊆ thin := fun _ h => GPSharpness.zero h

theorem inclusion : thin ⊆ singular := by
  intro v h
  exact Measure.MutuallySingular.symm (Measure.MutuallySingular.mk (show volume (N v) = 0 from h)
    (ae_iff.mp (SharpLocalClock.carried v).2) (by intro x _; exact em (x ∈ N v)))

theorem dichotomy (v : Circle) : v ∈ singular ↔ ¬ sigma v ≪ volume := by
  refine ⟨fun h ac => ?_, fun h => ?_⟩
  · exact (NeZero.ne (sigma v)) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ac h)
  exact tiny.pure ⟨-117,44,by norm_num [tiny],by norm_num [tiny]⟩ (grid_lattice 6) v h

theorem stable {v : Circle} {A : Set ℂ} {U : Set ℝ}
    (closed : IsCompact A) (op : IsOpen U) (sub : project v '' A ⊆ U) :
    ∀ᶠ w in 𝓝 v, project w '' A ⊆ U := by
  have cont : Continuous (fun q : Circle × ℂ => project q.1 q.2) :=
    Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  have h : ∀ᶠ w in 𝓝 v, ∀ z ∈ A, project w z ∈ U :=
    closed.eventually_forall_of_forall_eventually (fun z hz =>
      cont.continuousAt (op.mem_nhds (sub (mem_image_of_mem _ hz))))
  filter_upwards [h] with w hw
  rintro _ ⟨z,hz,rfl⟩
  exact hw z hz

theorem thin_open (δ : ℝ≥0∞) : IsOpen {v | volume (N v) < δ} := by
  apply isOpen_iff_mem_nhds.mpr
  intro v h
  obtain ⟨U,sub,op,small⟩ := (N v).exists_isOpen_lt_of_lt δ (μ:=volume) h
  filter_upwards [stable tiny.compact op sub] with w hw
  exact (measure_mono hw).trans_lt small

theorem thin_gdelta : IsGδ thin := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have eq : thin = ⋂ n, {v | volume (N v) < δ n} := by
    ext v
    rw [mem_iInter]
    change volume (N v) = 0 ↔ ∀ n, volume (N v) < δ n
    refine ⟨fun h n => h.trans_lt (pos n).1, fun h => ?_⟩
    exact le_antisymm (ge_of_tendsto lim (Eventually.of_forall fun n => (h n).le)) bot_le
  rw [eq]
  exact IsGδ.iInter_of_isOpen fun n => thin_open (δ n)

/-- The compact set may change with the precision δ. -/
def near (δ : ℝ≥0∞) : Set Circle := {v |
  ∃ (A : Set ℂ) (U : Set ℝ), IsCompact A ∧ IsOpen U ∧ project v '' A ⊆ U ∧
    tiny.natural Aᶜ < δ ∧ volume U < δ}

theorem near_open (δ : ℝ≥0∞) : IsOpen (near δ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨A,U,cp,op,sub,ha,hu⟩
  filter_upwards [stable cp op sub] with w hw
  exact ⟨A,U,cp,op,hw,ha,hu⟩

theorem near_of_singular {v : Circle} (h : v ∈ singular) {δ : ℝ≥0∞} (pos : 0 < δ) :
    v ∈ near δ := by
  obtain ⟨B,mb,zero,full⟩ := (show sigma v ⟂ₘ volume from h).symm
  obtain ⟨U,sub,op,small⟩ := B.exists_isOpen_lt_of_lt δ (zero.trans_lt pos)
  let C := project v ⁻¹' B
  have mc : MeasurableSet C := (continuous_project v).measurable mb
  have eq : tiny.natural Cᶜ = 0 := by
    rw [sigma,Measure.map_apply (continuous_project v).measurable mb.compl] at full
    exact full
  obtain ⟨A,inside,compact,loss⟩ := mc.exists_isCompact_diff_lt
    (measure_ne_top tiny.natural C) pos.ne'
  refine ⟨A,U,compact,op,image_subset_iff.mpr (inside.trans (preimage_mono sub)),?_,small⟩
  have bound : Aᶜ ⊆ C \ A ∪ Cᶜ := by tauto_set
  apply lt_of_le_of_lt ((measure_mono bound).trans (measure_union_le ..))
  rw [eq,add_zero]
  exact loss

theorem singular_gdelta : IsGδ singular := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have eq : singular = ⋂ n, near (δ n) := by
    ext v
    rw [mem_iInter]
    refine ⟨fun h n => near_of_singular h (pos n).1, fun h => ?_⟩
    apply Measure.mutuallySingular_of_disjoint
    intro η hη hvol
    apply le_bot_iff.mpr
    apply Measure.measure_univ_eq_zero.mp
    have bound (n : ℕ) : η univ ≤ δ n + δ n := by
      obtain ⟨A,U,_,op,inside,loss,small⟩ := h n
      have hpre : project v ⁻¹' Uᶜ ⊆ Aᶜ := compl_subset_compl.mpr (image_subset_iff.mp inside)
      have ac : sigma v Uᶜ ≤ δ n := by
        rw [sigma,Measure.map_apply (continuous_project v).measurable op.measurableSet.compl]
        exact (measure_mono hpre).trans loss.le
      rw [← measure_add_measure_compl op.measurableSet]
      exact add_le_add ((hvol U).trans small.le) ((hη Uᶜ).trans ac)
    have lim' : Tendsto (fun n => δ n + δ n) atTop (𝓝 0) := by
      simpa using lim.add lim
    exact le_antisymm (ge_of_tendsto lim' (Eventually.of_forall bound)) bot_le
  rw [eq]
  exact IsGδ.iInter_of_isOpen fun n => near_open (δ n)

end ConditionalPowers.GPExceptionalTopology
