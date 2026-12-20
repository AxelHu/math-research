import HolomorphicSpectra.Crossing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Uniqueness and the corner of the uncapped pressure
-/

noncomputable section
namespace HolomorphicSpectra
open Set Filter Topology

def quotient (A : Set Point) (d v : ℝ) : ℝ := (d - pressure A v) / v

variable {A : Set Point} {d u s v t : ℝ} {x : Point}

theorem contact_slope (h : IsCompact A) (hx : x ∈ A)
    (ex : pressure A u = line u x) (hd : DifferentiableAt ℝ (pressure A) u) :
    deriv (pressure A) u = -x.2 := by
  have lm : IsLocalMin (fun v => pressure A v - line v x) u := by
    apply Eventually.of_forall
    intro v
    change pressure A u - line u x ≤ pressure A v - line v x
    rw [ex, sub_self]
    exact sub_nonneg.mpr (le_pressure h hx v)
  have dl : HasDerivAt (fun v => line v x) (-x.2) u := by
    simpa only [line, one_mul] using ((hasDerivAt_id' u).mul_const x.2).const_sub x.1
  exact sub_eq_zero.mp (lm.hasDerivAt_eq_zero (hd.hasDerivAt.sub dl))

namespace Contact

theorem kink (g : Contact A d u s) (h : IsCompact A) :
    ¬ DifferentiableAt ℝ (pressure A) u := by
  intro hd
  obtain ⟨x, hx, xlo, ex⟩ := g.left
  obtain ⟨y, hy, yhi, ey⟩ := g.right
  have dx := contact_slope h hx ((g.pressure_value h).trans ex.symm) hd
  have dy := contact_slope h hy ((g.pressure_value h).trans ey.symm) hd
  linarith only [dx, dy, left_cost g.positive xlo ex, right_cost g.positive yhi ey]

theorem quotient_value (g : Contact A d u s) (h : IsCompact A) :
    quotient A d u = s := by
  unfold quotient
  rw [g.pressure_value h, sub_sub_cancel, mul_comm, mul_div_cancel_right₀ _ g.positive.ne']

theorem unique_max (g : Contact A d u s) (h : IsCompact A)
    (hv : 0 < v) (hne : v ≠ u) : quotient A d v < s := by
  apply (div_lt_iff₀ hv).mpr
  rcases lt_or_gt_of_ne hne with hvu | huv
  · obtain ⟨y, hy, yhi, ey⟩ := g.right
    have hys := right_cost g.positive yhi ey
    have m := le_pressure h hy v
    unfold line at ey m
    nlinarith only [ey, m, mul_pos (sub_pos.mpr hvu) (sub_pos.mpr hys)]
  obtain ⟨x, hx, xlo, ex⟩ := g.left
  have hxs := left_cost g.positive xlo ex
  have m := le_pressure h hx v
  unfold line at ex m
  nlinarith only [ex, m, mul_pos (sub_pos.mpr huv) (sub_pos.mpr hxs)]

theorem unique (g : Contact A d u s) (h : IsCompact A) (g' : Contact A d v t) :
    u = v ∧ s = t := by
  have huv : u = v := by
    by_contra hn
    have lt := g.unique_max h g'.positive (Ne.symm hn)
    have lt' := g'.unique_max h g.positive hn
    rw [g'.quotient_value h] at lt
    rw [g.quotient_value h] at lt'
    exact (lt_asymm lt lt')
  subst v
  exact ⟨rfl, (g.quotient_value h).symm.trans (g'.quotient_value h)⟩

end Contact

theorem dichotomy (h : IsCompact A) (ne : A.Nonempty) (d : ℝ) :
    (∀ c > 0, spatial A d c = stationary A d c) ∨
    ∃ u s, Contact A d u s ∧ (∀ c > 0, Strict A d c ↔ c < u) ∧
      ¬ DifferentiableAt ℝ (pressure A) u := by
  by_cases he : ∀ c > 0, spatial A d c = stationary A d c
  · exact Or.inl he
  push Not at he
  obtain ⟨c, hc, he⟩ := he
  have gap : Strict A d c := lt_of_le_of_ne (spatial_le_stationary h ne d c) he
  obtain ⟨u, s, _, g⟩ := gap.contact h ne hc
  exact Or.inr ⟨u, s, g, fun _ => g.exact_range h, g.kink h⟩

end HolomorphicSpectra
