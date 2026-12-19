import JointCap.GridTransfer
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Finite coupling weights of a stopped center and its actual continuation
under the source probability measure. -/

noncomputable section

open MeasureTheory Real
open scoped Classical

namespace JointCap

variable {V Y B ι : Type*}

variable [MeasurableSpace V] {μ : Measure V}

def cellProbability (μ : Measure V) (f : V → B) (z : B) : ℝ :=
  μ.real {x | f x = z}

theorem cellProbability_zero {f : V → B} {z : B} (h : ∀ᵐ x ∂μ, f x ≠ z) :
    cellProbability μ f z = 0 := by
  unfold cellProbability
  rw [← measureReal_empty (μ := μ)]
  apply measureReal_congr
  filter_upwards [h] with x hx
  exact propext (iff_of_false hx (Set.notMem_empty x))

theorem cellProbability_total [IsProbabilityMeasure μ] {f : V → B} {S : Finset B}
    (hm : ∀ z, MeasurableSet {x | f x = z}) (hs : ∀ᵐ x ∂μ, f x ∈ S) :
    ∑ z ∈ S, cellProbability μ f z = 1 := by
  have hd : (S : Set B).PairwiseDisjoint (fun z => {x | f x = z}) := by
    intro z _ w _ hne
    exact Set.disjoint_left.mpr fun _ hx hy => hne (Eq.trans (Eq.symm hx) hy)
  unfold cellProbability
  rw [← measureReal_biUnion_finset hd (fun z _ => hm z), ← probReal_univ (μ := μ)]
  apply measureReal_congr
  filter_upwards [hs] with x hx
  exact propext (iff_of_true (Set.mem_iUnion₂.mpr ⟨f x, hx, rfl⟩) (Set.mem_univ x))

theorem cellProbability_map [MeasurableSpace Y] (μ : Measure V)
    {g : V → Y} (hg : Measurable g) {f : Y → B}
    (hm : ∀ z, MeasurableSet {y | f y = z}) :
    cellProbability (μ.map g) f = cellProbability μ (f ∘ g) := by
  funext z
  unfold cellProbability Measure.real
  rw [Measure.map_apply hg (hm z)]
  rfl

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {K : Set (V →L[ℝ] Y)}

/-- The second index is a cell label, and the first index is a stopped word. -/
def continuationWeight (a : Family V) (μ : Measure V) (f : V → B) (i : a.I) (z : B) : ℝ :=
  a.p i * cellProbability μ (f ∘ a.atPoint i) z

structure CouplingRows (a : Family V) (μ : Measure V) (f : V → B)
    (k : a.I → B) (N : B → Set B) (S : Finset B) : Prop where
  nonneg : ∀ i z, 0 ≤ continuationWeight a μ f i z
  nearby : ∀ i z, 0 < continuationWeight a μ f i z → z ∈ N (k i)
  support : ∀ i z, 0 < continuationWeight a μ f i z → z ∈ S
  row : ∀ i, ∑ z ∈ S, continuationWeight a μ f i z = a.p i
  col : ∀ z, ∑ i, continuationWeight a μ f i z = cellProbability μ f z

variable [BorelSpace V]

theorem continuation_coupling [IsProbabilityMeasure μ] (ha : a.Valid μ K)
    {f : V → B} {k : a.I → B} {N : B → Set B}
    (hm : ∀ z, MeasurableSet {x | f x = z}) (hN : ∀ z, (N z).Finite)
    (hs : ∀ i, ∀ᵐ x ∂μ, f (a.atPoint i x) ∈ N (k i)) :
    ∃ S, CouplingRows a μ f k N S := by
  let S := Finset.univ.biUnion fun i => (hN (k i)).toFinset
  have hmem (i : a.I) (z : B) (hz : z ∈ N (k i)) : z ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hN _).mem_toFinset.mpr hz⟩
  have hnear (i : a.I) (z : B) (hz : 0 < continuationWeight a μ f i z) : z ∈ N (k i) := by
    by_contra hn
    have hzero : cellProbability μ (f ∘ a.atPoint i) z = 0 := by
      apply cellProbability_zero
      filter_upwards [hs i] with x hx
      exact fun he => hn (he ▸ hx)
    rw [continuationWeight, hzero, mul_zero] at hz
    exact lt_irrefl _ hz
  refine ⟨S, fun i _ => mul_nonneg (ha.nonneg i) measureReal_nonneg, hnear,
    fun i z hz => hmem i z (hnear i z hz), ?_, ?_⟩
  · intro i
    unfold continuationWeight
    rw [← Finset.mul_sum]
    have hm' (z : B) : MeasurableSet {x | (f ∘ a.atPoint i) x = z} :=
      (hm z).preimage (a.measurable_atPoint i)
    have hs' : ∀ᵐ x ∂μ, (f ∘ a.atPoint i) x ∈ S :=
      (hs i).mono fun _ hx => hmem i _ hx
    rw [cellProbability_total hm' hs', mul_one]
  · intro z
    exact (ha.law _ (hm z)).symm

variable [Fintype ι] {c n R M : ℝ} {φ : Y → EuclideanSpace ℝ ι}
  {Q : V →L[ℝ] Y}

omit [NormedSpace ℝ V] in
theorem measurable_cube_fiber {g : V → EuclideanSpace ℝ ι} (hg : Continuous g)
    (hc : 0 < c) (n : ℝ) (o : ι → ℝ) (z : ι → ℤ) :
    MeasurableSet {x | cubeLabel c n o (g x) = z} := by
  have he : {x | cubeLabel c n o (g x) = z} = ⋂ i,
      {x | g x i ∈ Set.Ico (o i + z i * (c * exp (-n)))
        (o i + (z i + (1 : ℝ)) * (c * exp (-n)))} := by
    ext x
    rw [Set.mem_setOf_eq, cubeLabel_eq_iff hc, Set.mem_iInter]
    rfl
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_Ico.preimage ((EuclideanSpace.proj i).continuous.comp hg).measurable

theorem centerCube_coupling [IsProbabilityMeasure μ] (ha : a.Valid μ K)
    (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (ht : ∀ i, n ≤ a.duration i) (hM : ‖Q‖ ≤ M)
    (hφ : Isometry φ) (hc : 0 < c) (o : ι → ℝ) :
    ∃ S, CouplingRows a μ (cubeLabel c n o ∘ φ ∘ Q)
      (centerCube a Q φ c n o) (cubeNeighbors c (M * R)) S := by
  apply continuation_coupling ha
    (measurable_cube_fiber (hφ.continuous.comp Q.continuous) hc n o)
    (fun z => (cubeNeighbors_card c (M * R) z).1)
  intro i
  filter_upwards [hx] with x hx'
  exact centerCube_neighbor (a := a) (i := i) hφ hc hM o (ha.contract i) (ht i) hx'

end JointCap
