import RareLevels.Region
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A small integral calculus for the allowance argument. The measure
may be scaled by a positive factor. No probability law is assumed. -/

noncomputable section
namespace RareLevels
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {f g : Ω → ℝ} {c d : ℝ}

def Below (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) :=
  Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ c

theorem Below.exact (hf : Integrable f μ) : Below μ f (∫ ω, f ω ∂μ) := ⟨hf,le_rfl⟩

theorem Below.relax (hf : Below μ f c) (h : c ≤ d) : Below μ f d :=
  ⟨hf.1,hf.2.trans h⟩

theorem Below.lower (hg : Below μ g c) (hf : Integrable f μ) (h : ∀ ω, f ω ≤ g ω) :
    Below μ f c := ⟨hf,(integral_mono hf hg.1 h).trans hg.2⟩

theorem Below.add (hf : Below μ f c) (hg : Below μ g d) :
    Below μ (fun ω => f ω + g ω) (c+d) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

theorem Below.scale (hf : Below μ f c) {r : ℝ} (hr : 0 ≤ r) :
    Below μ (fun ω => r * f ω) (r*c) := by
  refine ⟨hf.1.const_mul r,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.2 hr

theorem Below.all {I : Type*} [Fintype I] {a : I → ℝ} {h : I → Ω → ℝ}
    (hh : ∀ i, Below μ (h i) (a i)) :
    Below μ (fun ω => ∑ i, h i ω) (∑ i, a i) := by
  have hi : ∀ i ∈ univ, Integrable (h i) μ := fun i _ => (hh i).1
  refine ⟨integrable_finset_sum univ hi,?_⟩
  rw [integral_finset_sum univ hi]
  exact sum_le_sum fun i _ => (hh i).2

def masked {K : Type*} (r : Ω → K) (k : K) (f : Ω → ℝ) :=
  ({ω | r ω = k} : Set Ω).indicator f

omit [MeasurableSpace Ω] in
theorem masked_sum {K : Type*} [Fintype K] (r : Ω → K) (a : K → ℝ)
    (f : Ω → ℝ) (ω : Ω) :
    ∑ k, a k * masked r k f ω = a (r ω) * f ω := by
  classical
  rw [sum_eq_single (r ω)]
  · simp [masked]
  · intro k _ hk
    simp [masked,Ne.symm hk]
  · simp

omit [MeasurableSpace Ω] in
theorem masked_nonneg {K : Type*} (r : Ω → K) (k : K)
    (hf : ∀ ω, 0 ≤ f ω) (ω : Ω) : 0 ≤ masked r k f ω := by
  classical
  by_cases h : r ω = k
  · simpa [masked,h] using hf ω
  · simp [masked,h]

theorem hinge_integrable {x y : Ω → ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (s : ℝ) : Integrable (fun ω => hinge s (x ω) (y ω)) μ :=
  (hy.sub (hx.const_mul s)).sup (integrable_zero _ _ μ)

end RareLevels
