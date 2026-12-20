import WeightedSpectrum.FourCoding

/-! The finite symbol distribution, its iid extension, and the
probability of any Borel event after splitting off the first letter. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open MeasureTheory Finset Set

open Affine (prependLetter prependLetter_preserving streamLaw)

def symbolLaw (p : Law) : Measure Symbol :=
  Measure.sum fun e : Symbol =>
    ENNReal.ofReal (p.prob e.val) • Measure.dirac e

instance symbolLaw_prob (p : Law) :
    IsProbabilityMeasure (symbolLaw p) := by
  constructor
  rw [symbolLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  have h := fun e => (p.pos e).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => h e.val)]
  have he : (∑ e : Symbol, p.prob e.val) =
      ∑ e ∈ alphabet, p.prob e :=
    alphabet.sum_attach _
  rw [he, p.total, ENNReal.ofReal_one]

theorem symbolLaw_singleton {p : Law} (e : Symbol) :
    (symbolLaw p).real {e} = p.prob e.val := by
  rw [measureReal_def, symbolLaw, Measure.sum_apply _ (measurableSet_singleton e), tsum_fintype]
  simp [Measure.smul_apply, Set.indicator]
  exact (p.pos e.val).le

/-- The independent letters have the stated probabilities also on
events testing the complete infinite tail. -/
theorem source_decompose {p : Law}
    {U : Set Address} (hU : MeasurableSet U) :
    (streamLaw (symbolLaw p)).real U =
      ∑ e : Symbol, p.prob e.val *
        (streamLaw (symbolLaw p)).real {z | prependLetter (e,z) ∈ U} := by
  let P := symbolLaw p
  let V : Symbol → Set Address := fun e => {z | prependLetter (e,z) ∈ U}
  let W : Symbol → Set (Symbol × Address) := fun e => {e} ×ˢ V e
  have hp := prependLetter_preserving P
  have he : prependLetter ⁻¹' U = ⋃ e : Symbol, W e := by
    ext ⟨e,z⟩
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨e, rfl, hz⟩
    · intro hz
      obtain ⟨e', he', hz'⟩ := mem_iUnion.mp hz
      change e = e' at he'
      subst e'
      exact hz'
  have hm : ∀ e : Symbol, MeasurableSet (W e) := by
    intro e
    refine (measurableSet_singleton _).prod ?_
    exact (hp.measurable.comp (measurable_const.prodMk measurable_id)) hU
  have hd : Pairwise (Function.onFun Disjoint W) := by
    intro e e' h
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact h ((show z.1 = e from hz.1).symm.trans hz'.1)
  rw [← hp.measureReal_preimage hU.nullMeasurableSet, he, measureReal_iUnion_fintype hd hm]
  refine sum_congr rfl fun e _ => ?_
  rw [show W e = ({e} : Set Symbol) ×ˢ V e from rfl, measureReal_prod_prod,
    symbolLaw_singleton]

end WeightedSpectrum.Four.System
