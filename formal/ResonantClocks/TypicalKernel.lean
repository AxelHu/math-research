import ResonantClocks.StrictKernel

/-! A common least optimizer. Only pointwise attainment is needed.
Generic attainment comes from an actual point in the full-measure set. -/
noncomputable section
namespace ResonantClocks.LabelTests
open MeasureTheory Filter Topology Real
open SimilarityDimension ResonantClocks.CodedEscape
open PadicOverlap Module ResonantClocks.GenericRank ResonantClocks.Sublevel ResonantClocks.LabelPrice

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))

variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable (H : Set (Y →ₗ[ℝ] Y))

omit [FiniteDimensional ℝ Y] in
theorem least_transfer {f g : Submodule ℝ Y → ℝ} {d : ℝ} {U : Submodule ℝ Y}
    (ha : attains H f d) (hc : leastKernel H f d U)
    (hle : ∀ V, f V ≤ g V) (he : f U = g U) :
    attains H g d ∧ leastKernel H g d U := by
  have hu := he.symm.trans hc.2.1
  refine ⟨⟨⟨U,hc.1,hu⟩,fun V hv => (ha.2 V hv).trans (hle V)⟩,hc.1,hu,?_⟩
  intro V hv heq
  exact hc.2.2 _ hv (le_antisymm ((hle V).trans_eq heq) (ha.2 V hv))

def value (L : Y →ₗ[ℝ] Z) (h : Submodule ℝ Y → ℝ) (V : Submodule ℝ Y) : ℝ :=
  finrank ℝ (V.map L) + h V

def genericValue {X : Type*} (Ω : Set X) (L : X → Y →ₗ[ℝ] Z)
    (h : Submodule ℝ Y → ℝ) (V : Submodule ℝ Y) : ℝ :=
  maximumRank (fun a : Ω => L a.val) V + h V

theorem typical_kernel (hf : ∀ i, (D i).Full) {Ω : Set (∀ i, E i)}
    (ho : IsOpen Ω) (hΩ : IsPreconnected Ω) (hm : law D Ω ≠ 0)
    (L : (∀ i, E i) → Y →ₗ[ℝ] Z)
    (hL : ∀ y, AnalyticOnNhd ℝ (fun x => L x y) Ω)
    {h : Submodule ℝ Y → ℝ} {S : Set (Submodule ℝ Y)} (hs : S.Countable)
    (hS : ∀ V ∈ S, Stable H V) (hr : ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧ h U = h V)
    (hsub : submodular H h)
    (d : (∀ i, E i) → ℝ) (ha : ∀ x ∈ Ω, attains H (value (L x) h) (d x)) :
    ∃ U ∈ S, ∃ s : ℝ, attains H (genericValue Ω L h) s ∧
      leastKernel H (genericValue Ω L h) s U ∧ (∀ x ∈ Ω, d x ≤ s) ∧
      ∀ᵐ x ∂(law D).restrict Ω, d x = s ∧ leastKernel H (value (L x) h) (d x) U := by
  have hle (x) (hx : x ∈ Ω) (V : Submodule ℝ Y) :
      value (L x) h V ≤ genericValue Ω L h V :=
    add_le_add_left (Nat.cast_le.mpr
      (le_ciSup (rankFamily_bounded (fun a : Ω => L a.val) V) (⟨x,hx⟩ : Ω))) _
  have he : ∀ᵐ x ∂(law D).restrict Ω, ∃ U ∈ S, leastKernel H (value (L x) h) (d x) U ∧
      attains H (genericValue Ω L h) (d x) ∧ leastKernel H (genericValue Ω L h) (d x) U := by
    rw [ae_restrict_iff' ho.measurableSet]
    filter_upwards [simultaneous D hf ho hΩ L hL hs] with x hx
    intro hmem
    obtain ⟨U,hu,hc⟩ := countable_least hS hr hsub (L x) (ha x hmem)
    refine ⟨U,hu,hc,least_transfer H (ha x hmem) hc (hle x hmem) ?_⟩
    unfold value genericValue
    rw [hx hmem U hu]
  obtain ⟨a,_,U,hu,_,hb,hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm he
  refine ⟨U,hu,d a,hb,hc,fun x hx => ((ha x hx).2 U hc.1).trans
    ((hle x hx U).trans_eq hc.2.1),?_⟩
  filter_upwards [he] with x hx
  obtain ⟨V,_,hv,hb',hc'⟩ := hx
  have heq := attains_unique hb' hb
  have heU : V = U := le_antisymm (hc'.2.2 _ hc.1 (hc.2.1.trans heq.symm))
    (hc.2.2 _ hc'.1 (hc'.2.1.trans heq))
  exact ⟨heq,heU ▸ hv⟩

end ResonantClocks.LabelTests
