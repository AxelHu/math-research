import EntropyIncrements.GaussRotate
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Two correlated standard normal observations

A pair of orthogonal coordinates gives a symmetric bilinear form on real
Gaussian L². Here we use representatives throughout, including in all
statements about zeros of the first two moments.
-/

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

namespace EntropyIncrements.Gauss.Correlated

structure Pair where
  ρ : ℝ
  τ : ℝ
  left : 0 ≤ ρ
  right : 0 ≤ τ
  unit : ρ^2 + τ^2 = 1

def norm2 (f : ℝ → ℝ) := ∫ x, f x ^ 2 ∂std

def mom (f : ℝ → ℝ) := ∫ x, f x * x ∂std

def cross (B : Pair) (f g : ℝ → ℝ) :=
  ∫ z : ℝ × ℝ, f z.1 * g (B.ρ*z.1+B.τ*z.2) ∂std.prod std

theorem norm2_nonneg (f : ℝ → ℝ) : 0 ≤ norm2 f :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem integral_pull {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : α → β} {f : β → ℝ}
    (hp : MeasurePreserving p μ ν) (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  have hm : AEStronglyMeasurable f (μ.map p) := by rwa [hp.map_eq]
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

theorem integral_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have aux {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      ⟪hu.toLp u, hv.toLp v⟫ = (∫ x, u x * v x ∂μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact mul_comm (v x) (u x)
  simpa only [aux, sq] using real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)

variable (B : Pair) {f g : ℝ → ℝ}

theorem cross_int (hf : MemLp f 2 std) (hg : MemLp g 2 std) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g (B.ρ*z.1+B.τ*z.2)) (std.prod std) :=
  (hf.comp_measurePreserving measurePreserving_fst).integrable_mul
    (hg.comp_measurePreserving (mix_std _ _ B.unit))

theorem cross_sq (hf : MemLp f 2 std) (hg : MemLp g 2 std) :
    cross B f g ^ 2 ≤ norm2 f * norm2 g := by
  have hp : MeasurePreserving Prod.fst (std.prod std) std := measurePreserving_fst
  have hq := mix_std _ _ B.unit
  have h := integral_mul_sq (hf.comp_measurePreserving hp) (hg.comp_measurePreserving hq)
  simp only [Function.comp_apply] at h
  rw [integral_pull hp hf.integrable_sq.aestronglyMeasurable,
      integral_pull hq hg.integrable_sq.aestronglyMeasurable] at h
  exact h

theorem cross_symm (hf : MemLp f 2 std) (hg : MemLp g 2 std) :
    cross B f g = cross B g f := by
  unfold cross
  rw [← integral_pull (rotate _ _ B.unit) (cross_int B hg hf).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  have h : B.ρ*(B.ρ*z.1+B.τ*z.2)+B.τ*(B.τ*z.1-B.ρ*z.2) = z.1 := by
    calc
      _ = (B.ρ^2+B.τ^2)*z.1 := by ring
      _ = _ := by rw [B.unit, one_mul]
  exact (mul_comm _ _).trans (congrArg (fun u => g (B.ρ*z.1+B.τ*z.2)*f u) h.symm)

theorem cross_id (hf : MemLp f 2 std) :
    cross B f (fun x => x) = B.ρ * mom f := by
  have hp : MeasurePreserving Prod.fst (std.prod std) std := measurePreserving_fst
  have hq : MeasurePreserving Prod.snd (std.prod std) std := measurePreserving_snd
  have ha : Integrable (fun z : ℝ × ℝ => f z.1 * z.1) (std.prod std) :=
    (hf.comp_measurePreserving hp).integrable_mul (std_mem.comp_measurePreserving hp)
  have hb : Integrable (fun z : ℝ × ℝ => f z.1 * z.2) (std.prod std) :=
    (hf.comp_measurePreserving hp).integrable_mul (std_mem.comp_measurePreserving hq)
  calc
    _ = ∫ z : ℝ × ℝ, B.ρ * (f z.1*z.1) + B.τ * (f z.1*z.2) ∂std.prod std := by
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = _ := by
      rw [integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul,
        integral_const_mul, integral_prod_mul f (fun x => x), std_id,
        integral_fun_fst (μ := std) (ν := std) (fun x => f x*x)]
      simp [mom]

theorem id_cross (hg : MemLp g 2 std) :
    cross B (fun x => x) g = B.ρ * mom g :=
  (cross_symm B std_mem hg).trans (cross_id B hg)

theorem cross_sub_left {h : ℝ → ℝ} (hf : MemLp f 2 std) (hg : MemLp g 2 std)
    (hh : MemLp h 2 std) :
    cross B (fun x => f x - g x) h = cross B f h - cross B g h := by
  simp only [cross, sub_mul]
  exact integral_sub (cross_int B hf hh) (cross_int B hg hh)

theorem cross_sub_right {h : ℝ → ℝ} (hf : MemLp f 2 std) (hg : MemLp g 2 std)
    (hh : MemLp h 2 std) :
    cross B f (fun x => g x - h x) = cross B f g - cross B f h := by
  simp only [cross, mul_sub]
  exact integral_sub (cross_int B hf hg) (cross_int B hf hh)

theorem cross_mul_left (r : ℝ) (f g : ℝ → ℝ) :
    cross B (fun x => r * f x) g = r * cross B f g := by
  simp only [cross, mul_assoc, integral_const_mul]

theorem cross_mul_right (r : ℝ) (f g : ℝ → ℝ) :
    cross B f (fun x => r * g x) = r * cross B f g := by
  unfold cross
  simp_rw [mul_left_comm (f _) r]
  rw [integral_const_mul]

end EntropyIncrements.Gauss.Correlated
