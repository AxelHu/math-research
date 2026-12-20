import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy from a measurable subset of each stopping cylinder

A finite partition is used for the parents. The measure on each parent
can be nonatomic. Each selected subset pays a fixed proportion of the
energy of its own parent.
-/

namespace DerivativeDecay

open MeasureTheory Filter

noncomputable section

variable {X I : Type*} [MeasurableSpace X] [Fintype I] {μ : Measure X} [IsFiniteMeasure μ]

structure Partition (μ : Measure X) (I : Type*) where
  cell : I → Set X
  measurable : ∀ i, MeasurableSet (cell i)
  pos : ∀ i, 0 < μ.real (cell i)
  cover : ⋃ i, cell i = Set.univ
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)

namespace Partition

variable (P : Partition μ I)

omit [IsFiniteMeasure μ] in
theorem sum_cells {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in P.cell i, f x ∂μ := by
  have h := integral_biUnion_finset (μ := μ) (f := f) Finset.univ
    (s := P.cell) (fun i _ => P.measurable i)
    (fun i _ j _ hij => P.disjoint i j hij)
    (fun _ _ => hf.integrableOn)
  simpa only [Finset.mem_univ, Set.iUnion_true, P.cover, setIntegral_univ] using h

omit [Fintype I] in
theorem cell_loss (i : I) {S : Set X} (hm : MeasurableSet S) (hs : S ⊆ P.cell i)
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    {b t : ℝ} (ht : 0 ≤ t) (hmass : b * μ.real (P.cell i) ≤ μ.real S)
    (hrel : ∀ x ∈ P.cell i, ∀ y ∈ S, t * f x ≤ g y) :
    b * t * (∫ x in P.cell i, f x ∂μ) ≤ ∫ x in P.cell i, g x ∂μ := by
  have hl : (∫ x in S, g x ∂μ) ≤ ∫ x in P.cell i, g x ∂μ :=
    setIntegral_mono_set hg.integrableOn (Eventually.of_forall hgn)
      (Eventually.of_forall hs)
  have hbound : ∀ x ∈ P.cell i,
      (b * μ.real (P.cell i) * t) * f x ≤ ∫ y in P.cell i, g y ∂μ := by
    intro x hx
    calc
      _ = b * μ.real (P.cell i) * (t * f x) := by ring
      _ ≤ μ.real S * (t * f x) := mul_le_mul_of_nonneg_right hmass
        (mul_nonneg ht (hfn x))
      _ = ∫ _ in S, t * f x ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in S, g y ∂μ := setIntegral_mono_on
        (integrable_const _).integrableOn hg.integrableOn hm (hrel x hx)
      _ ≤ _ := hl
  have hsum := setIntegral_mono_on
    ((hf.const_mul (b * μ.real (P.cell i) * t)).integrableOn)
    (integrable_const _).integrableOn (P.measurable i) hbound
  rw [integral_const_mul, setIntegral_const, smul_eq_mul] at hsum
  exact le_of_mul_le_mul_left (by linarith only [hsum]) (P.pos i)

theorem integral_loss (S : I → Set X) (hm : ∀ i, MeasurableSet (S i))
    (hs : ∀ i, S i ⊆ P.cell i)
    {f f' : X → ℝ} (hf : Integrable f μ) (hf' : Integrable f' μ)
    (hfn : ∀ x, 0 ≤ f x) (hdec : ∀ x, f' x ≤ f x)
    {b t : ℝ} (ht : 0 ≤ t)
    (hmass : ∀ i, b * μ.real (P.cell i) ≤ μ.real (S i))
    (hrel : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ S i, t * f x ≤ f y - f' y) :
    (∫ x, f' x ∂μ) ≤ (1 - b * t) * ∫ x, f x ∂μ := by
  have hg : Integrable (fun x => f x - f' x) μ := hf.sub hf'
  have step : b * t * (∫ x, f x ∂μ) ≤ ∫ x, f x - f' x ∂μ := by
    rw [P.sum_cells hf, P.sum_cells hg, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => P.cell_loss i (hm i) (hs i) hf hg hfn
      (fun x => sub_nonneg.mpr (hdec x)) ht (hmass i) (hrel i)
  rw [integral_sub hf hf'] at step
  linarith

omit [Fintype I] in
theorem pointwise_bound {f : X → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) {m C : ℝ} (hC : 0 ≤ C)
    (mass : ∀ i, m ≤ μ.real (P.cell i))
    (local_bound : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, f x ≤ C * f y)
    (x : X) : m * f x ≤ C * ∫ y, f y ∂μ := by
  have hx : x ∈ ⋃ i, P.cell i := by rw [P.cover]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hdom := setIntegral_mono_on
    (integrable_const _).integrableOn (hf.const_mul C).integrableOn
    (P.measurable i) (local_bound i x hi)
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hdom
  have hle : (∫ y in P.cell i, f y ∂μ) ≤ ∫ y, f y ∂μ := by
    rw [← setIntegral_univ (μ := μ) (f := f)]
    exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall (Set.subset_univ _))
  exact (mul_le_mul_of_nonneg_right (mass i) (hn x)).trans
    (hdom.trans (mul_le_mul_of_nonneg_left hle hC))

end Partition

end
end DerivativeDecay
