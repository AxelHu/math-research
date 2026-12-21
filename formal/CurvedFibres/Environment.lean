import CurvedFibres.MainExponential
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The label environment and the two independent digit samples

E records labels, B samples the special digits and A samples the others.
An actual revealed symbol may depend on both E and B. The output restriction
is measurable in E alone and does not inspect the sampled special digits.
-/

open MeasureTheory Set Metric TopologicalSpace Real
open scoped ENNReal

noncomputable section

namespace CurvedFibres.Split

variable {E A B Y I : Type*} [MeasurableSpace E] [MeasurableSpace B] [MeasurableSpace A]
  [NormedAddCommGroup Y] [MeasurableSpace Y]
  (M : Split (E × B) A Y)

/-- Special randomness does not affect any main summand. -/
def Separate : Prop :=
  ∀ i e b b' a, M.main i ((e,b),a) = M.main i ((e,b'),a)

theorem main_eq (hs : M.Separate) (e : E) (b b' : B) (a : A) :
    M.mainPoint ((e,b),a) = M.mainPoint ((e,b'),a) :=
  tsum_congr fun i => hs i e b b' a

theorem mainLaw_eq (hs : M.Separate) (P : Measure A) (e : E) (b b' : B) :
    M.mainLaw P (e,b) = M.mainLaw P (e,b') := by
  unfold mainLaw
  rw [funext (M.main_eq hs e b b')]

def sparseLaw (Q : Measure B) (e : E) : Measure Y :=
  Q.map (fun b => ∑' i, M.sparse i (e,b))

variable [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
  (ρ : Measure E) (Q : Measure B) (P : Measure A)
  [IsProbabilityMeasure Q] [IsProbabilityMeasure P]

theorem measurable_sparse (e : E) :
    Measurable fun b => ∑' i, M.sparse i (e,b) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n b => ∑ i ∈ Finset.range n, M.sparse i (e,b))
    (fun n => Finset.measurable_sum _ fun i _ =>
      (M.meas_sparse i).comp measurable_prodMk_left) ?_
  apply tendsto_pi_nhds.mpr
  intro b
  exact (Summable.of_norm_bounded ((summable_geometric_of_lt_one M.ht M.ht').mul_left M.C)
    (fun i => M.bound_sparse i (e,b))).hasSum.tendsto_sum_nat

/-- The conditional convolution identity for arbitrary nonnegative
measurable test functions. -/
theorem convolution (hs : M.Separate) (b₀ : B) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂((ρ.prod Q).prod P).map M.point) =
    ∫⁻ e, ∫⁻ y, f y ∂((M.mainLaw P (e,b₀)).conv (M.sparseLaw Q e)) ∂ρ := by
  have hmeas : Measurable fun z => f (M.point z) := hf.comp M.measurable_point
  rw [lintegral_map hf M.measurable_point, lintegral_prod _ hmeas.aemeasurable,
    lintegral_prod _ (hmeas.lintegral_prod_right' (ν := P)).aemeasurable]
  apply lintegral_congr
  intro e
  have hm : Measurable fun a => M.mainPoint ((e,b₀),a) :=
    M.measurable_mainPoint.comp measurable_prodMk_left
  haveI : IsProbabilityMeasure (M.mainLaw P (e,b₀)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : IsProbabilityMeasure (M.sparseLaw Q e) :=
    Measure.isProbabilityMeasure_map (M.measurable_sparse e).aemeasurable
  rw [Measure.conv_comm, Measure.lintegral_conv hf]
  have hg : Measurable fun x => ∫⁻ y, f (x + y) ∂M.mainLaw P (e,b₀) :=
    (hf.comp measurable_add).lintegral_prod_right'
  rw [sparseLaw, lintegral_map hg (M.measurable_sparse e)]
  apply lintegral_congr
  intro b
  have hv : Measurable fun y => f ((∑' i, M.sparse i (e,b)) + y) :=
    hf.comp (measurable_const.add measurable_id)
  rw [mainLaw, lintegral_map hv hm]
  apply lintegral_congr
  intro a
  change f (M.mainPoint ((e,b),a) + _) = _
  rw [M.main_eq hs e b b₀ a, add_comm]

variable [IsProbabilityMeasure ρ]

/-- The retained main measure is a measurable function of the label
sequence alone. The discarded mass is averaged over the label law. -/
theorem conditional_main [Fintype I] [Nonempty I] (q : ℕ)
    (b₀ : B) (hs : M.Separate)
    (label : ℕ → E × B → I) (hlabel : M.Adapted label)
    {a S : ℝ} (ha : 0 < a) (ht : M.t ≤ exp (-a)) (hS : 0 < S)
    (hslack : historyRate (Fintype.card I) a + q * log 2 ≤ S)
    (hsource : Spatial (((ρ.prod Q).prod P).map M.point) S)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      ∃ ν : E → Measure Y, Measurable ν ∧
        (∀ e b, ν e ≤ M.mainLaw P (e,b)) ∧
        (∫⁻ e, 1 - ν e univ ∂ρ) ≤ ENNReal.ofReal (C * exp (-c * n)) ∧
        ∀ e y r, mesh n ≤ r → r ≤ 1 →
          ν e (closedBall y r) ≤ ENNReal.ofReal
            (mesh n ^ (-γ) * (2 * r) ^ q) := by
  obtain ⟨C,c,hC,hc,h⟩ := M.main_exponential (ρ.prod Q) P q label hlabel ha ht hS hslack
    hsource hγ
  refine ⟨C,c,hC,hc,?_⟩
  intro n
  obtain ⟨ν,hm,hi,hν,hcost,hball⟩ := h n
  refine ⟨fun e => ν (e,b₀), hm.comp measurable_prodMk_right, ?_, ?_, ?_⟩
  · intro e b
    rw [M.mainLaw_eq hs P e b b₀]
    exact hν _
  · have hmeas : Measurable fun z => 1 - ν z univ :=
      measurable_const.sub ((Measure.measurable_coe MeasurableSet.univ).comp hm)
    rw [lintegral_prod _ hmeas.aemeasurable] at hcost
    refine Eq.trans_le ?_ hcost
    apply lintegral_congr
    intro e
    have he (b : B) : ν (e,b) = ν (e,b₀) :=
      hi _ _ (M.mainLaw_eq hs P e b b₀)
    simp only [he, lintegral_const, measure_univ, mul_one]
  · exact fun e => hball (e,b₀)

end CurvedFibres.Split
