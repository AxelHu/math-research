import SpectralSampling.Square

/-!
# Finite sections of a countable family of eigenfunctions

Only ordinary measurable representatives of square integrable functions
are used. We do not posit a conditional Parseval identity.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {μ : Measure ℝ}

def eigenAt (μ : Measure ℝ) (t : ℝ) (f : ℝ → ℂ) :=
  ∀ᵐ x ∂μ, f (twice x) = unitPhase t * f x

structure Waves (μ : Measure ℝ) where
  preserves : MeasurePreserving twice μ μ
  phase : ℕ → ℝ
  distinct : Function.Injective (fun i => unitPhase (phase i))
  coeff : ℕ → ℝ → ℂ
  square : ∀ i, Square μ (coeff i)
  eigen : ∀ i, eigenAt μ (phase i) (coeff i)

theorem orthogonal {s t : ℝ} {f g : ℝ → ℂ}
    (h : MeasurePreserving twice μ μ) (hf : Measurable f) (hg : Measurable g)
    (ef : eigenAt μ s f) (eg : eigenAt μ t g) (hne : unitPhase s ≠ unitPhase t) :
    (∫ x, f x * conj (g x) ∂μ) = 0 := by
  have hm : Measurable (fun x => f x * conj (g x)) :=
    hf.mul (Complex.continuous_conj.measurable.comp hg)
  have hi : (∫ x, f x * conj (g x) ∂μ) =
      (unitPhase s * conj (unitPhase t)) * ∫ x, f x * conj (g x) ∂μ := by
    conv_lhs => rw [← integral_iterate h 1 hm]
    refine Eq.trans ?_ (integral_const_mul (μ := μ) (unitPhase s * conj (unitPhase t)) (fun x => f x * conj (g x)))
    apply integral_congr_ae
    filter_upwards [ef,eg] with x hx hy
    simp only [Function.iterate_one, hx, hy, map_mul]
    ring
  have ht : unitPhase t * conj (unitPhase t) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, phase_norm]
    norm_num
  by_contra hn
  have he := mul_right_cancel₀ hn ((one_mul _).trans hi)
  apply hne
  calc
    unitPhase s = unitPhase s * (unitPhase t * conj (unitPhase t)) := by rw [ht,mul_one]
    _ = (unitPhase s * conj (unitPhase t)) * unitPhase t := by ring
    _ = unitPhase t := by rw [← he, one_mul]

namespace Waves

variable (s : Waves μ)

def restrict {B : Set ℝ} (hB : Stable μ B) : Waves (μ.restrict B) where
  preserves := hB.preserves s.preserves
  phase := s.phase
  distinct := s.distinct
  coeff := s.coeff
  square i := (s.square i).restrict _
  eigen i := ae_restrict_of_ae (s.eigen i)

def sectionSum (m : ℕ) (x : ℝ) := ∑ i ∈ Finset.range m, s.coeff i x

def weight (x : ℝ) (i : ℕ) := ‖s.coeff i x‖^2

def head (m : ℕ) (x : ℝ) := ∑ i ∈ Finset.range m, s.weight x i

theorem sectionSum_sq (m : ℕ) : Square μ (s.sectionSum m) := Square.sum s.square m

theorem head_int (m : ℕ) : Integrable (s.head m) μ :=
  integrable_finset_sum _ (fun i _ => (s.square i).sq)

theorem head_meas (m : ℕ) : Measurable (s.head m) :=
  Finset.measurable_sum _ (fun i _ => (s.square i).meas.norm.pow_const _)

theorem head_stable (m : ℕ) : ∀ᵐ x ∂μ, s.head m (twice x) = s.head m x := by
  have he : ∀ᵐ x ∂μ, ∀ i, s.coeff i (twice x) = unitPhase (s.phase i) * s.coeff i x :=
    ae_all_iff.mpr s.eigen
  filter_upwards [he] with x hx
  unfold head weight
  simp only [hx, norm_mul, phase_norm, one_mul]

theorem coeff_iterate (i r : ℕ) :
    ∀ᵐ x ∂μ, s.coeff i (twice^[r] x) = unitPhase ((r:ℝ)*s.phase i) * s.coeff i x := by
  simp only [phase_multiple]
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [(s.preserves.iterate r).quasiMeasurePreserving.ae (s.eigen i), ih]
      with x hx hy
    rw [Function.iterate_succ_apply', hx, hy, pow_succ']
    ring

theorem select {g : ℝ → ℂ} {i m : ℕ} (hi : i < m)
    (hg : Square μ g) (eg : eigenAt μ (s.phase i) g) :
    (∫ x, s.sectionSum m x * conj (g x) ∂μ) = ∫ x, s.coeff i x * conj (g x) ∂μ := by
  unfold sectionSum
  simp only [Finset.sum_mul]
  rw [integral_finset_sum _ (fun j _ => (s.square j).pair hg)]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
  intro j _ hji
  exact orthogonal s.preserves (s.square j).meas hg.meas (s.eigen j) eg
    (fun h => hji (s.distinct h))

theorem energy (m : ℕ) :
    (∫ x, ‖s.sectionSum m x‖^2 ∂μ) = ∫ x, s.head m x ∂μ := by
  have he (x : ℝ) : ((‖s.sectionSum m x‖^2:ℝ) : ℂ) =
      ∑ i ∈ Finset.range m, s.sectionSum m x * conj (s.coeff i x) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Finset.mul_sum, ← map_sum]
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [he]
  rw [integral_finset_sum _ (fun i _ => (s.sectionSum_sq m).pair (s.square i))]
  unfold head weight
  simp only [Complex.ofReal_sum]
  rw [integral_finset_sum _ (fun i _ => (s.square i).sq.ofReal)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [s.select (Finset.mem_range.mp hi) (s.square i) (s.eigen i)]
  simp only [Complex.mul_conj, Complex.sq_norm]

end Waves
end
end SpectralSampling
