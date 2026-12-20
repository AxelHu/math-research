import SpectralThresholds.Mean

/-! Unit-modulus coordinates, displacements, and finite sums of
Koopman eigenfunctions. The input functions are only specified a.e. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function MeasurableSpace Finset
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

structure Coordinate (μ : Measure α) (T : α → α) (b : ℕ) (e : α → ℂ) : Prop where
  preserve : MeasurePreserving T μ μ
  radix : 2 ≤ b
  measurable : AEStronglyMeasurable e μ
  unit : ∀ x, ‖e x‖ = 1
  step : ∀ x, e (T x) = e x ^ b

def shiftDiff (T : α → α) (h : ℕ) (f : α → ℂ) := f ∘ T^[h] - f

def energy (μ : Measure α) (T : α → α) (f : α → ℂ) :=
  μ[fun x => ‖f x‖^2 | invariants T]

def displacement (μ : Measure α) (T : α → α) (e : α → ℂ) (h : ℕ) :=
  energy μ T (shiftDiff T h e)

structure Packet (μ : Measure α) (T : α → α) where
  freq : Finset ℂ
  part : ℂ → α → ℂ
  unit : ∀ c ∈ freq, ‖c‖ = 1
  square : ∀ c ∈ freq, MemLp (part c) 2 μ
  eigen : ∀ c ∈ freq, part c ∘ T =ᵐ[μ] c • part c

namespace Packet

variable (F : Packet μ T)

def value := ∑ c ∈ F.freq, F.part c

def scale (a : ℂ → ℂ) : Packet μ T where
  freq := F.freq
  part := fun c => a c • F.part c
  unit := F.unit
  square := fun c hc => (F.square c hc).const_mul _
  eigen := by
    intro c hc
    filter_upwards [F.eigen c hc] with x hx
    change F.part c (T x) = c * F.part c x at hx
    change a c * F.part c (T x) = c * (a c * F.part c x)
    rw [hx, mul_left_comm]

lemma mem : MemLp F.value 2 μ := by
  have hf := memLp_finset_sum F.freq (f := F.part) fun c hc => F.square c hc
  have eq : F.value = fun x => ∑ c ∈ F.freq, F.part c x := by
    funext x
    simp only [value, sum_apply]
  exact eq.symm ▸ hf

lemma eigen_iterate (hT : MeasurePreserving T μ μ) {c : ℂ} (hc : c ∈ F.freq) (n : ℕ) :
    F.part c ∘ T^[n] =ᵐ[μ] (c^n) • F.part c := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [hT.quasiMeasurePreserving.ae_eq ih, F.eigen c hc] with x hx hy
    change F.part c (T^[n] (T x)) = c^n * F.part c (T x) at hx
    change F.part c (T x) = c * F.part c x at hy
    change F.part c (T^[n+1] x) = c^(n+1)*F.part c x
    rw [iterate_succ_apply, hx, hy, pow_succ, mul_assoc]

lemma shifted (hT : MeasurePreserving T μ μ) (h : ℕ) :
    shiftDiff T h F.value =ᵐ[μ] (F.scale fun c => c^h-1).value := by
  have ha : ∀ᵐ x ∂μ, ∀ c ∈ F.freq, F.part c (T^[h] x) = c^h * F.part c x :=
    (ae_ball_iff F.freq.countable_toSet).mpr fun _ hc => F.eigen_iterate hT hc h
  filter_upwards [ha] with x hx
  simp only [shiftDiff, value, scale, comp_apply, Pi.sub_apply, sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun c hc => by rw [hx c hc, sub_mul, one_mul]

lemma norm_measurable (hT : MeasurePreserving T μ μ) {c : ℂ} (hc : c ∈ F.freq) :
    AEStronglyMeasurable[invariants T] (fun x => ‖F.part c x‖) μ := by
  apply invariant_measurable hT (F.square c hc).norm.aestronglyMeasurable
  filter_upwards [F.eigen c hc] with x hx
  change F.part c (T x) = c * F.part c x at hx
  change ‖F.part c (T x)‖ = ‖F.part c x‖
  rw [hx, norm_mul, F.unit c hc, one_mul]

end Packet

variable {b : ℕ} {e : α → ℂ}

lemma shift_mem {f : α → ℂ} (hT : MeasurePreserving T μ μ) (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (shiftDiff T n f) 2 μ :=
  (hf.comp_measurePreserving (hT.iterate n)).sub hf

lemma energy_nonneg (μ : Measure α) (T : α → α) (f : α → ℂ) :
    0 ≤ᵐ[μ] energy μ T f :=
  condExp_nonneg <| Eventually.of_forall fun _ => sq_nonneg _

lemma energy_congr {f g : α → ℂ} (T : α → α) (he : f =ᵐ[μ] g) :
    energy μ T f =ᵐ[μ] energy μ T g := by
  apply condExp_congr_ae
  filter_upwards [he] with x hx
  simp only [hx]

variable [IsFiniteMeasure μ]

lemma Coordinate.mem (h : Coordinate μ T b e) : MemLp e 2 μ :=
  MemLp.of_bound h.measurable 1 (Eventually.of_forall fun x => (h.unit x).le)

end SpectralThresholds
