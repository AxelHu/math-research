import CutOverlaps.PairLocalize

/-! The logarithmic derivative cocycle in a linearizing chart.
The common repeated prefix will disappear from the main term,
while the outer word will contribute just a small error. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Swap
open TestGeometry

variable {h g u v p : ℝ → ℝ} {c x : ℝ}

def residue (h p : ℝ → ℝ) (x : ℝ) := reading p x - reading h x

theorem split (hh : Regular h) (hp : Regular p) (hu : Regular u)
    (hx : x ∈ segment) (ux : u x ∈ segment) :
    reading (p ∘ u) x = residue h p (u x) + twist h u x + reading h x := by
  unfold residue twist
  rw [hp.add hu hx ux,hh.add hu hx ux]
  ring

theorem cocycle (hh : Regular h) (hu : Regular u) (hv : Regular v)
    (inv : MapsTo u segment segment) (hx : x ∈ segment) (vx : v x ∈ segment) :
    twist h (u ∘ v) x = twist h u (v x) + twist h v x := by
  unfold twist
  rw [←Function.comp_assoc, (hh.compose hu inv).add hv hx vx,hh.add hv hx vx]
  ring

theorem linearized (q : Linearizer g c) (hg : Regular g)
    (inv : MapsTo g segment segment) (hc : c ∈ segment) (hx : x ∈ segment) :
    twist q.h g x = reading g c := by
  unfold twist reading Angles.radial
  rw [deriv_comp x ((coordinate q).diff (inv hx)) (hg.diff hx),q.rule _ hx,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hg.nz _ hc)) (norm_ne_zero_iff.mpr (q.regular _ hx)),
    add_div,add_sub_cancel_right]

theorem power (q : Linearizer g c) (hg : Regular g)
    (inv : MapsTo g segment segment) (hc : c ∈ segment)
    (n : ℕ) (hx : x ∈ segment) : twist q.h g^[n] x = n * reading g c := by
  obtain ⟨diff,rule⟩ := q.iterated_rule inv hg.smooth n hx
  unfold twist reading Angles.radial
  rw [deriv_comp x ((coordinate q).diff (inv.iterate n hx)) diff,rule,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero n (hg.nz _ hc)))
      (norm_ne_zero_iff.mpr (q.regular _ hx)),
    add_div,add_sub_cancel_right,norm_pow,Real.log_pow,mul_div_assoc]

theorem exchanged (q : Linearizer g c) (hg : Regular g) (hu : Regular u) (hv : Regular v)
    (ig : MapsTo g segment segment) (iu : MapsTo u segment segment) (iv : MapsTo v segment segment)
    (hc : c ∈ segment) (hx : x ∈ segment) :
    twist q.h (g ∘ u ∘ v) x - twist q.h (u ∘ g ∘ v) x =
      delta (twist q.h u) g (v x) := by
  have vv := iv hx
  rw [cocycle (coordinate q) hg (hu.compose hv iv) ig hx (iu vv),
    cocycle (coordinate q) hu (hg.compose hv iv) iu hx (ig vv),
    cocycle (coordinate q) hu hv iu hx vv,cocycle (coordinate q) hg hv ig hx vv,
    Function.comp_apply,Function.comp_apply,linearized q hg ig hc (iu vv),
    linearized q hg ig hc vv,delta]
  ring

end CutOverlaps.Line.Swap
