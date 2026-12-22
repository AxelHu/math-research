import CutOverlaps.PairProduct
import CutOverlaps.LineAffineTail
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The logarithmic derivative in the base used by the angular
experiment. No sign convention is needed for a decreasing map. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Swap
open Angles Components TestGeometry

variable {A : Type*} {f : A → ℝ → ℝ}
    {u v : ℝ → ℝ} {x y : ℝ} {m : ℕ}

def reading (u : ℝ → ℝ) (x : ℝ) := radial (deriv u x)

structure Regular (u : ℝ → ℝ) : Prop where
  smooth : AnalyticOnNhd ℝ u segment
  nz : ∀ x ∈ segment, deriv u x ≠ 0

theorem letter (s : Interval f) (i : A) : Regular (f i) :=
  ⟨s.analytic i,fun x hx => abs_pos.mp (s.slope i x hx).1⟩

theorem coordinate {c : ℝ} (q : Linearizer u c) : Regular q.h :=
  ⟨q.analytic,q.regular⟩

theorem Regular.diff (h : Regular u) (hx : x ∈ segment) : DifferentiableAt ℝ u x :=
  (h.smooth _ hx).differentiableAt

theorem Regular.compose (h : Regular u) (k : Regular v) (inv : MapsTo v segment segment) :
    Regular (u ∘ v) where
  smooth := h.smooth.comp k.smooth inv
  nz x hx := by
    rw [deriv_comp x (h.diff (inv hx)) (k.diff hx)]
    exact mul_ne_zero (h.nz _ (inv hx)) (k.nz _ hx)

theorem Regular.add (h : Regular u) (k : Regular v) (hx : x ∈ segment)
    (hv : v x ∈ segment) :
    reading (u ∘ v) x = reading u (v x) + reading v x := by
  unfold reading radial
  rw [deriv_comp x (h.diff hv) (k.diff hx),norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (h.nz _ hv)) (norm_ne_zero_iff.mpr (k.nz _ hx)),
    add_div]

theorem Regular.analytic (h : Regular u) : AnalyticOnNhd ℝ (reading u) segment := by
  have eq : reading u = fun x => Real.log (deriv u x) / Real.log 2 := by
    funext t
    rw [reading,radial,Real.norm_eq_abs,Real.log_abs]
  rw [eq]
  intro t ht
  have a := h.smooth.deriv t ht
  have b : AnalyticAt ℝ (fun y => Real.log (deriv u y)) t := by
    rcases (h.nz t ht).lt_or_gt with neg|pos
    · simpa only [Pi.neg_apply,Real.log_neg_eq_log] using a.neg.log (neg_pos.mpr neg)
    exact a.log pos
  simpa only [div_eq_mul_inv] using b.mul
    (analyticAt_const (v := (Real.log 2)⁻¹))

theorem forward [Nonempty A] (s : Interval f) (u : Word A m) :
    MapsTo (product f u) segment segment :=
  compose_invariant s.forward m (extend u)

theorem regular [Nonempty A] (s : Interval f) (u : Word A m) :
    Regular (product f u) := by
  suffices ∀ n : ℕ, Regular (composeMaps f n (extend u)) from this m
  intro n
  induction n with
  | zero => exact ⟨analyticOnNhd_id,fun x _ => by simp [composeMaps]⟩
  | succ n ih =>
    rw [composeMaps]
    exact ih.compose (letter s _) (s.forward _)

end CutOverlaps.Line.Swap
