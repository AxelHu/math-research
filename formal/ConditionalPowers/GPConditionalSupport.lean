import ConditionalPowers.GPLengthEquivalence
import Mathlib.MeasureTheory.Measure.Support

/-! At typical projected values all intersecting symbolic cylinders
have positive conditional mass, including at overlaps. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPConditionalSupport

open Set Function Filter Metric MeasureTheory ProbabilityTheory GaussianPins
open scoped ENNReal
open GPWords GPMassEstimate GPScalarSlices OriginalSharpGP
open GPProjectedCylinders GPExceptionalDirections GPLengthEquivalence

variable {n : ℕ}

def cell (w : Word n) := tiny.wordMap n w '' tiny.attractor
abbrev κ (v : Circle) := condDistrib id (project v) tiny.natural

theorem compact (w : Word n) : IsCompact (cell w) := by
  have h : Continuous (tiny.wordMap n w) := by
    have eq : tiny.wordMap n w = fun z => tiny.wordMap n w 0 + tiny.b⁻¹^n * z :=
      funext (affine w)
    rw [eq]
    fun_prop
  exact tiny.compact.image h

theorem prefix_mem (w : Word n) (x : Stream) (hx : x ∈ symbolic w) : tiny.code x ∈ cell w :=
  ⟨_,mem_range_self _,(word w x hx).symm⟩

/-- A cylinder assigned zero conditional mass at a set of values
gives zero tail probability to the affine pullback of those values. -/
theorem branch_zero (v : Circle) (w : Word n) :
    sigma (v * spin n) (branch v w ⁻¹' {y | κ v y (cell w) = 0}) = 0 := by
  let Z := {y | κ v y (cell w) = 0}
  have mc := (compact w).measurableSet
  have obs_meas := (continuous_project v).measurable
  have kmeas := Kernel.measurable_coe (κ v) mc
  have mZ : MeasurableSet Z := measurableSet_eq_fun kmeas measurable_const
  have zero : (tiny.natural.restrict (cell w)).map (project v) Z = 0 := by
    rw [ConditionalKernel.map_restrict_eq_withDensity_condDistrib tiny.natural obs_meas mc,
      withDensity_apply _ mZ]
    apply (lintegral_eq_zero_iff kmeas).mpr
    exact ae_restrict_of_forall_mem mZ (fun _ hy => hy)
  rw [Measure.map_apply obs_meas mZ,Measure.restrict_apply (obs_meas mZ),
    System.natural,Measure.map_apply tiny.code_continuous.measurable
      ((obs_meas mZ).inter mc)] at zero
  apply pull_event v w Z mZ
  apply measure_mono_null _ zero
  rintro x ⟨hx,hz⟩
  exact ⟨hz,prefix_mem w x hx⟩

theorem lift (v : Circle) (w : Word n) {p : ℝ → Prop} (ae : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ y ∂volume, ∀ z, branch v w z = y → p z := by
  let bad := {y | ¬∀ z, branch v w z = y → p z}
  have inj : Injective (branch v w) := by
    intro a b h
    exact mul_left_cancel₀ (rad_pos n).ne' (add_left_cancel h)
  have sub : branch v w ⁻¹' bad ⊆ {z | ¬p z} := by
    intro z hz hz'
    exact hz fun x hx => (inj hx).symm ▸ hz'
  have zero := measure_mono_null sub (ae_iff.mp ae)
  rw [length] at zero
  exact ae_iff.mpr ((mul_eq_zero.mp zero).resolve_left
    (ENNReal.ofReal_pos.mpr (scale_pos n)).ne')

/-- The exceptional scalar set is removed before choosing a point
of the fibre. The quantifier over all preimages is intentional. -/
def allBranches (v : Circle) (y : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Word n) (z : ℝ), branch v w z = y →
    z ∈ N (v * spin n) → exactSlice (v * spin n) z ∧ 0 < κ v y (cell w)

theorem allBranches_ae {v : Circle} (tails : ∀ n, full (v * spin n)) :
    ∀ᵐ y ∂volume, allBranches v y := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro w
  have pos : ∀ᵐ z ∂volume.restrict (N (v * spin n)),
      0 < κ v (branch v w z) (cell w) := by
    have h := (tails n).2.2.1 (branch_zero v w)
    exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hz => pos_iff_ne_zero.mpr hz
  have ae := (ae_restrict_iff' (SharpLocalClock.carried (v * spin n)).1.measurableSet).mp
    ((tails n).2.2.2.and pos)
  filter_upwards [lift v w ae] with y hy z hz ha
  subst y
  exact hy z rfl ha

theorem covers {v : Circle} {y : ℝ} (all : allBranches v y) :
    slice v y ⊆ (κ v y).support := by
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hu
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp hu
  have shrinks := tendsto_nhdsWithin_iff.mp GPRecurrentDensity.shrinks
  obtain ⟨n,small⟩ := (shrinks.1.eventually (gt_mem_nhds pos)).exists
  let w := addr n x
  let z := obs (v * spin n) (drop n x)
  have pre : x ∈ symbolic w := fun _ => rfl
  have eq : branch v w z = y := (project_word v w x pre).symm.trans hx
  have hz : z ∈ N (v * spin n) := mem_image_of_mem _ (mem_range_self _)
  apply lt_of_lt_of_le (all n w z eq hz).2
  apply measure_mono
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  apply sub
  apply mem_ball.mpr
  rw [word w x pre,tiny.word_sim]
  have limit := tiny.prefix_bound 0 b (drop n x) (by simp)
  rw [pow_zero,inv_one,one_mul] at limit
  have short := limit.trans (by norm_num [System.diamBound,tiny] : tiny.diamBound ≤ 25)
  have radius_eq : tiny.N⁻¹ ^ n = radius n := by rw [inv_pow]; rfl
  rw [radius_eq]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left short (rad_pos n).le).trans_eq
    (mul_comm _ _)) small

theorem inside (v : Circle) :
    ∀ᵐ y ∂sigma v, (κ v y).support ⊆ slice v y := by
  have car := ConditionalKernel.ae_condDistrib_of_address tiny.natural
    (continuous_project v).measurable (fun _ z => z ∈ tiny.attractor)
    (tiny.compact.measurableSet.preimage measurable_snd) GPScalarSlices.carried
  have fib := ConditionalKernel.ae_condDistrib_fibre tiny.natural (continuous_project v).measurable
  filter_upwards [car,fib] with y hy he
  apply Measure.support_subset_of_isClosed
    (tiny.compact.isClosed.inter (isClosed_singleton.preimage (continuous_project v)))
  exact (hy.and he).mono fun _ h => ⟨h.1,h.2⟩

end ConditionalPowers.GPConditionalSupport
