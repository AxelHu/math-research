import AnalyticSpectrum.Uncross.Trim
import AnalyticSpectrum.Uncross.Weights
import AnalyticSpectrum.Uncross.Compact

/-! A short flag of positive weights decreasing every objective.
The input is one arbitrary probability measure on the compact lattice.
There is no finiteness or countability requirement on the objectives. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [Lattice X] [OrderTop X] {D : Dimension X}
    (P : Profile D) {J : Type*}

structure ShortFlag (P : Profile D) (s : Finset X) (w : X → ℝ) : Prop where
  positive : ∀ x ∈ s, 0 < w x
  total : ∑ x ∈ s, w x = 1
  ordered : Ordered (s : Set X)
  rank : StrictMonoOn P.rank (s : Set X)
  nullity : StrictMonoOn P.nullity (s : Set X)
  length : s.card ≤ 1 + min (P.rank ⊤) (D.dim ⊤ - P.rank ⊤)

/-- Exact finite compression. No approximation of the input weights is needed. -/
theorem Profile.shorten (s : Finset X) (w : X → ℝ) (hs : Ordered (s : Set X))
    (hw : ∀ x ∈ s, 0 ≤ w x) (ht : ∑ x ∈ s, w x = 1)
    (g : J → X → ℝ) (hg : ∀ i, P.Compatible (g i)) :
    ∃ t : Finset X, ∃ b : X → ℝ, t ⊆ s ∧ ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * g i y ≤ ∑ x ∈ s, w x * g i x := by
  classical
  let φ : X → X := fun x => Classical.choose (P.representative s g x)
  have hφ (x : X) (hx : x ∈ s) :
      φ x ∈ s ∧ (∀ i, g i (φ x) ≤ g i x) ∧ P.Reduced s g (φ x) :=
    Classical.choose_spec (P.representative s g x) hx
  let t := atoms s w φ
  have hgood (y : X) (hy : y ∈ t) : y ∈ s ∧ P.Reduced s g y := by
    obtain ⟨x, hx, rfl⟩ := atom_mem s w φ hy
    exact ⟨(hφ x hx).1, (hφ x hx).2.2⟩
  have hsub : t ⊆ s := fun _ hy => (hgood _ hy).1
  have ho : Ordered (t : Set X) := fun x hx y hy => hs x (hsub hx) y (hsub hy)
  have hstep {x y : X} (hx : x ∈ t) (hy : y ∈ t) (h : x < y) :=
    P.reduced_step hg (hgood x hx).1 (hgood y hy).1 (hgood x hx).2 (hgood y hy).2 h
  have hr : StrictMonoOn P.rank (t : Set X) := fun _ hx _ hy h => (hstep hx hy h).1
  have hn : StrictMonoOn P.nullity (t : Set X) := fun _ hx _ hy h => (hstep hx hy h).2
  refine ⟨t, pushed s w φ, hsub, ⟨fun _ hy => atom_pos s w φ hy,
    pushed_total s w φ hw ht, ho, hr, hn, ?_⟩, ?_⟩
  · have ha := ho.card_le P.rank_mono hr
    have hb := ho.card_le P.nullity_mono hn
    have he := P.split ⊤
    omega
  · intro i
    dsimp only [t]
    rw [pushed_sum s w φ hw]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ((hφ x hx).2.1 i) (hw x hx)

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [OrderClosedTopology X]

theorem Profile.short_flag (hc : Continuous D.score) (op : Operations X)
    (ξ : ProbabilityMeasure X) (g : J → X → ℝ) (hg : ∀ i, LowerSemicontinuous (g i))
    (hi : ∀ i, Test (g i)) (hs : ∀ i, Submodular (g i)) (hp : ∀ i, P.Compatible (g i)) :
    ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * g i y ≤ ∫ x, g i x ∂(ξ : Measure X) := by
  classical
  obtain ⟨μ, ho, hbound, _⟩ := D.ordered_law hc op ξ g hg hi hs
  let s := (ho.finite D).toFinset
  have hsupp : (s : Set X) = (μ : Measure X).support := Set.Finite.coe_toFinset _
  have hfull : (s : Set X) ∈ ae (μ : Measure X) := by
    rw [hsupp]
    exact Measure.support_mem_ae
  have hchain : Ordered (s : Set X) := by
    rw [hsupp]
    exact ho
  let w : X → ℝ := fun x => (μ : Measure X).real {x}
  have hw : ∀ x ∈ s, 0 ≤ w x := fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨t, b, _, htb, ht⟩ := P.shorten s w hchain hw (total_atoms μ s hfull) g hp
  refine ⟨t, b, htb, fun i => (ht i).trans ?_⟩
  exact (integral_atoms μ s hfull (hi i)).symm.trans_le (hbound i)

end AnalyticSpectrum.Uncross
