import ChainOptima.Obstruction.Realize
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Summable pointwise linear weights define genuine finite measures
on the positive parameters. The linear extensions of all set masses
are evaluated by absolutely convergent series. -/

noncomputable section
namespace TangentChains

open MeasureTheory SharpChain.Sample
open scoped Classical

variable {α E : Type*} [AddCommGroup E] [Module ℝ E]

theorem summable_span {K : Set E} (hk : Submodule.span ℝ K = ⊤)
    {u : α → E →ₗ[ℝ] ℝ} (hs : ∀ p ∈ K, Summable (fun x => u x p)) (p : E) :
    Summable (fun x => u x p) := by
  have hp : p ∈ Submodule.span ℝ K := by rw [hk]; trivial
  induction hp using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ ix iy => simpa only [map_add] using ix.add iy
  | smul a x _ ih => simpa only [map_smul,smul_eq_mul] using ih.mul_left a

def linearMass (u : α → E →ₗ[ℝ] ℝ) (hs : ∀ p, Summable (fun x => u x p))
    (A : Set α) : E →ₗ[ℝ] ℝ where
  toFun p := ∑' x, A.indicator (fun y => u y p) x
  map_add' p q := by
    simp only [map_add,Set.indicator_add]
    exact ((hs p).indicator A).tsum_add ((hs q).indicator A)
  map_smul' a p := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul]
    rw [← ((hs p).indicator A).tsum_mul_left a]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]

variable [MeasurableSpace α]

def atomicLaw (w : α → ℝ) : Measure α :=
  Measure.sum (fun x => ENNReal.ofReal (w x) • Measure.dirac x)

theorem atomic_finite {w : α → ℝ} (hs : Summable w) : IsFiniteMeasure (atomicLaw w) := by
  constructor
  rw [atomicLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  exact hs.tsum_ofReal_lt_top

variable [MeasurableSingletonClass α]

theorem atomic_point {w : α → ℝ} (hn : ∀ x, 0 ≤ w x) (x : α) :
    atom (atomicLaw w) x = w x := by
  unfold atom
  rw [measureReal_def,atomicLaw,Measure.sum_apply _ (measurableSet_singleton x),tsum_eq_single x]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_singleton x),
      mul_one,ENNReal.toReal_ofReal (hn x)]
  intro y hy
  simp [Measure.smul_apply,hy]

theorem linearMass_eval [Countable α] (u : α → E →ₗ[ℝ] ℝ)
    (hs : ∀ p, Summable (fun x => u x p)) {p : E} (hn : ∀ x, 0 ≤ u x p) (A : Set α) :
    linearMass u hs A p = (atomicLaw (fun x => u x p)).real A := by
  let f := fun x => u x p
  have hp : ∀ x, 0 ≤ A.indicator f x := Set.indicator_nonneg (fun x _ => hn x)
  have he : atomicLaw f A = ENNReal.ofReal (∑' x, A.indicator f x) := by
    rw [atomicLaw,Measure.sum_apply _ (Set.to_countable A).measurableSet,
      ENNReal.ofReal_tsum_of_nonneg hp ((hs p).indicator A)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A <;> simp [Measure.smul_apply,Measure.dirac_apply,hx]
  rw [measureReal_def,he,ENNReal.toReal_ofReal (tsum_nonneg hp)]
  rfl

end TangentChains
