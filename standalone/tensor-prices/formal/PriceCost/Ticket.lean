module

public import NormDual.Arrows

/-!
# Finite conversions from one source

A ticket records a finite derivation and its cost in linear units.
Every leaf is a copy of the same source. The two directions of scaling
avoid any need for an inverse law on the presentation of tensors.
Both composition laws below are derived rules.
-/

@[expose] public section
namespace PhasePrices

open Real

variable {T : Type*} [CommMonoid T]

/-- A finite conversion from src to a specified target, with its total cost. -/
inductive Ticket (S : Model T) (src : T) : T → ℝ → Prop
  | id : Ticket S src src 1
  | step {x y : T} {a : ℝ} (h : S.step x y) :
      Ticket S src x a → Ticket S src y a
  | scale (r : ℝ) {x : T} {a : ℝ} :
      Ticket S src x a → Ticket S src (S.scale r x) (exp r * a)
  | unscale (r : ℝ) {x : T} {a : ℝ} :
      Ticket S src (S.scale r x) a → Ticket S src x (exp (-r) * a)
  | sum {x y z : T} {a b : ℝ} (h : S.sum x y z) :
      Ticket S src x a → Ticket S src y b → Ticket S src z (a + b)

variable {S : Model T} {x y z u v : T} {a b : ℝ}

namespace Ticket

theorem pos (h : Ticket S x y a) : 0 < a := by
  induction h with
  | id => exact one_pos
  | step _ _ ih => exact ih
  | scale r _ ih => exact mul_pos (exp_pos r) ih
  | unscale r _ ih => exact mul_pos (exp_pos (-r)) ih
  | sum _ _ _ ih ik => exact add_pos ih ik

/-- Substitute a derivation of the initial input at every leaf while
carrying an extra factor through the whole derivation. -/
theorem transport (h : Ticket S x y a) (z : T) (hu : Ticket S u (z * x) b) :
    Ticket S u (z * y) (b * a) := by
  induction h with
  | id =>
    rw [mul_one]
    exact hu
  | step hs _ ih => exact .step (S.step_mul z hs) ih
  | scale r _ ih =>
    rw [← S.scale_mul,mul_left_comm b]
    exact .scale r ih
  | unscale r _ ih =>
    rw [← S.scale_mul] at ih
    rw [mul_left_comm b]
    exact .unscale r ih
  | sum hs _ _ ih ik =>
    rw [mul_add]
    exact .sum (S.sum_mul z hs) ih ik

theorem serial (hx : Ticket S x y a) (hy : Ticket S y z b) :
    Ticket S x z (a * b) := by
  have he : Ticket S x (1 * y) a := by simpa only [one_mul] using hx
  simpa only [one_mul] using hy.transport 1 he

theorem carry (h : Ticket S x y a) (z : T) : Ticket S (z * x) (z * y) a := by
  simpa only [one_mul] using h.transport z (.id : Ticket S (z * x) (z * x) 1)

theorem parallel (hx : Ticket S x y a) (hu : Ticket S u v b) :
    Ticket S (x * u) (y * v) (a * b) := by
  apply hu.transport y
  rw [mul_comm x u,mul_comm y u]
  exact hx.carry u

/-- Project a single source to a scaled copy of the unit and undo the scale. -/
theorem project (S : Model T) (x : T) : Ticket S x 1 (exp (-S.lower x)) := by
  simpa only [mul_one] using
    (Ticket.unscale (S := S) (S.lower x) (.step (S.project x) (.id : Ticket S x x 1)))

end Ticket

/-- An expansion of the target alone provides a finite ticket from every source. -/
theorem UnitExpansion.ticket {y : T} (h : UnitExpansion S y) (x : T) :
    ∃ a : ℝ, Ticket S x y a := by
  induction h with
  | term hs r => exact ⟨_,.scale r (.step hs (.project S x))⟩
  | sum hs _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a + b,.sum hs ha hb⟩

/-- Testing a finite conversion requires only one normalized slice.
In particular the slice need not satisfy any product inequality. -/
theorem Ticket.test (h : Ticket S x y a) {f : T → ℝ} (hf : Slice S f) :
    exp (f y - f x) ≤ a := by
  induction h with
  | id => rw [sub_self,exp_zero]
  | step hs _ ih =>
    exact (exp_le_exp.mpr (sub_le_sub (hf.mono hs) le_rfl)).trans ih
  | scale r _ ih =>
    rw [hf.scale,add_sub_assoc,exp_add]
    exact mul_le_mul_of_nonneg_left ih (exp_pos r).le
  | unscale r _ ih =>
    rw [hf.scale,add_sub_assoc,exp_add,mul_comm (exp r)] at ih
    rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos r)]
    exact ih
  | sum hs _ _ ih ik =>
    refine le_trans ?_ (add_le_add ih ik)
    rw [exp_sub,exp_sub,exp_sub,← add_div]
    exact div_le_div_of_nonneg_right (hf.tri hs) (exp_pos _).le

end PhasePrices
