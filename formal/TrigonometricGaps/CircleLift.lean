import TrigonometricGaps.Minimum
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Missing arcs and lifts of probabilities on the unit circle

The real parameter `c` is the centre of the complementary closed interval,
so the missing open arc has midpoint `c + 1/2`. All lengths here are in turns.
-/

noncomputable section

open Set MeasureTheory

namespace TrigonometricGaps.Circle

/-- The quotient map to the unit circle. -/
def project (x : ℝ) : UnitAddCircle := x

theorem continuous_project : Continuous project := AddCircle.continuous_mk' (1 : ℝ)

/-- The open arc cuts the fundamental interval at the left endpoint of
the retained closed interval. Length one omits just the point `project c`
from the arc itself. -/
def openArc (c g : ℝ) : Set UnitAddCircle :=
  project '' Ioo (c + (1 - g) / 2) (c - (1 - g) / 2 + 1)

/-- A missing open arc means disjointness from the topological support. -/
def Omits (τ : Measure UnitAddCircle) (c g : ℝ) : Prop :=
  Disjoint τ.support (openArc c g)

/-- The representative in the half-open interval `[a,a+1)`. -/
def representative (a : ℝ) (z : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIco 1 a z).val

theorem measurable_representative (a : ℝ) : Measurable (representative a) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 a).measurable

theorem project_representative (a : ℝ) (z : UnitAddCircle) :
    project (representative a z) = z :=
  (AddCircle.measurableEquivIco 1 a).symm_apply_apply z

private theorem rep_mem {a b : ℝ} {z : UnitAddCircle}
    (hz : z ∉ project '' Ioo b (a + 1)) : representative a z ∈ Icc a b := by
  have hx : representative a z ∈ Ico a (a + 1) :=
    (AddCircle.measurableEquivIco 1 a z).property
  exact ⟨hx.1, le_of_not_gt fun h => hz
    ⟨representative a z, ⟨h, hx.2⟩, project_representative a z⟩⟩

/-- In particular, the endpoints of the missing arc are allowed in the support. -/
theorem openArc_compl (c : ℝ) {g : ℝ} (hg : g ≤ 1) :
    (openArc c g)ᶜ = project '' Icc (c - (1 - g) / 2) (c + (1 - g) / 2) := by
  let a := c - (1 - g) / 2
  let b := c + (1 - g) / 2
  have hab : a ≤ b := by unfold a b; linarith
  change (project '' Ioo b (a + 1))ᶜ = project '' Icc a b
  ext z
  constructor
  · intro hz
    exact ⟨representative a z, rep_mem hz, project_representative a z⟩
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hya : y ∈ Ico a (a + 1) := ⟨hab.trans hy.1.le, hy.2⟩
    have hxa : x ∈ Ico a (a + 1) := ⟨hx.1, (hx.2.trans_lt hy.1).trans hy.2⟩
    have hxy : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hya hxa).mp he
    exact hy.1.not_ge (hxy ▸ hx.2)

theorem isOpen_openArc (c : ℝ) {g : ℝ} (hg : g ≤ 1) : IsOpen (openArc c g) := by
  rw [← isClosed_compl_iff, openArc_compl c hg]
  exact (isCompact_Icc.image continuous_project).isClosed

/-- The arc has exactly the indicated measure for the unit circle of total volume one. -/
theorem volume_openArc (c : ℝ) {g : ℝ} (hg : g ≤ 1) :
    volume (openArc c g) = ENNReal.ofReal g := by
  let a := c - (1 - g) / 2
  let b := c + (1 - g) / 2
  have hab : a ≤ b := by unfold a b; linarith
  have hsub : Ioo b (a + 1) ⊆ Ioc b (b + 1) :=
    fun _ hx => ⟨hx.1, hx.2.le.trans (add_le_add_left hab _)⟩
  have hpre : project ⁻¹' openArc c g ∩ Ioc b (b + 1) = Ioo b (a + 1) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      let e := (AddCircle.equivIoc (1 : ℝ) b).symm
      have he : e ⟨y, hsub hy⟩ = e ⟨x, hx⟩ := hxy
      have hyx : y = x := congrArg Subtype.val (e.injective he)
      exact hyx ▸ hy
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hsub hx⟩
  rw [AddCircle.add_projection_respects_measure 1 b (isOpen_openArc c hg).measurableSet]
  change volume (project ⁻¹' openArc c g ∩ Ioc b (b + 1)) = _
  rw [hpre, Real.volume_Ioo, show a + 1 - b = g by unfold a b; ring]

theorem omits_iff_support {τ : Measure UnitAddCircle} {c g : ℝ} (hg : g ≤ 1) :
    Omits τ c g ↔
      τ.support ⊆ project '' Icc (c - (1 - g) / 2) (c + (1 - g) / 2) := by
  rw [← openArc_compl c hg, Omits, Set.disjoint_left]
  rfl

/-- Lifting uses the measurable representative, including a cut through a possible atom.
Conversely, every probability on the complementary closed interval projects to a
probability avoiding the open arc. -/
theorem omits_iff_lift {τ : Measure UnitAddCircle} [IsProbabilityMeasure τ]
    {c g : ℝ} (hg : g ≤ 1) :
    Omits τ c g ↔ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - (1 - g) / 2) (c + (1 - g) / 2) ∧ μ.map project = τ := by
  let a := c - (1 - g) / 2
  let b := c + (1 - g) / 2
  constructor
  · intro h
    have hm := measurable_representative a
    refine ⟨τ.map (representative a), Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
    · apply Measure.support_subset_of_isClosed isClosed_Icc
      change ∀ᵐ x ∂τ.map (representative a), x ∈ Icc a b
      rw [ae_map_iff hm.aemeasurable (p := fun x => x ∈ Icc a b) measurableSet_Icc]
      have hsup : ∀ᵐ z ∂τ, z ∈ τ.support := Measure.support_mem_ae
      exact hsup.mono fun z hz => rep_mem (Set.disjoint_left.mp h hz)
    · rw [Measure.map_map continuous_project.measurable hm]
      have hinv : project ∘ representative a = id := funext (project_representative a)
      rw [hinv, Measure.map_id]
  · rintro ⟨μ, _, hs, rfl⟩
    rw [omits_iff_support hg]
    have hc : IsClosed (project '' Icc a b) := (isCompact_Icc.image continuous_project).isClosed
    apply Measure.support_subset_of_isClosed hc
    change ∀ᵐ z ∂μ.map project, z ∈ project '' Icc a b
    rw [ae_map_iff continuous_project.measurable.aemeasurable
      (p := fun z => z ∈ project '' Icc a b) hc.measurableSet]
    have hsup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
    exact hsup.mono fun x hx => ⟨x, hs hx, rfl⟩

/-- Fourier coefficient of a measure, using Mathlib's negative character. -/
def coefficient (τ : Measure UnitAddCircle) (n : ℕ) : ℂ :=
  ∫ z, fourier (-(n : ℤ)) z ∂τ

theorem coefficient_map (μ : Measure ℝ) (n : ℕ) :
    coefficient (μ.map project) n = Dual.fourier μ n := by
  unfold coefficient Dual.fourier
  rw [integral_map_of_stronglyMeasurable continuous_project.measurable
    ((fourier (T := 1) (-(n : ℤ))).continuous.stronglyMeasurable)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change fourier (-(n : ℤ)) (x : UnitAddCircle) = Dual.wave n x
  rw [fourier_coe_apply, Dual.wave]
  congr 1
  push_cast
  ring

end TrigonometricGaps.Circle
