import CutOverlaps.HistoryPlaneTwist
import CutOverlaps.PairCurveMetric

/-! The reference generator and auxiliary coordinate are chosen on
the original domain. Its center lies in the compact observation set. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open HolomorphicOverlaps Function

structure Reference (f : A → ℂ → ℂ) (K Δ : Set ℂ) where
  family : RealMultipliers.OpenFamily Δ f
  d : Distortion.Data f K
  sub : K ⊆ Δ
  i : A
  o : ℂ
  mem : o ∈ K
  fixed : f i o = o
  H : ℂ → ℂ
  coord : Linearizer Δ (f i) H o (deriv (f i) o)
  norm : deriv H o = 1

theorem reference (family : RealMultipliers.OpenFamily Δ f)
    (d : Distortion.Data f K) (sub : K ⊆ Δ) (live : K.Nonempty) (i : A) :
    Nonempty (Reference f K Δ) := by
  obtain ⟨o,ho,fix⟩ := (family.fixed_point [i] (by simp)).1.exists
  have small : ‖deriv (f i) o‖ < 1 := ((family.fixed_point [i] (by simp)).2 _ ho fix).2
  have reg := open_regular family i
  have mem := (open_trapped family i).fixed family.op family.conn.isPreconnected
    reg ho fix d.compact.isClosed live sub (d.forward i)
  obtain ⟨E,compact,inside,maps⟩ := open_trapped family i
  obtain ⟨H,h,norm⟩ := reg.linearize family.op family.conn.isPreconnected compact inside
    maps ho fix rfl small (family.letter i).inj
  exact ⟨⟨family,d,sub,i,o,mem,fix,H,h,norm⟩⟩

namespace Reference

variable (c : Reference f K Δ)

def multiplier := deriv (f c.i) c.o

theorem nz : c.multiplier ≠ 0 := c.family.regular c.i _ c.coord.center

def arm (n : ℕ) (j : A) := (f c.i)^[n] ∘ f j

theorem stays (n : ℕ) (j : A) : MapsTo (c.arm n j) Δ Δ :=
  ((c.family.letter c.i).maps.iterate n).comp (c.family.letter j).maps

theorem enters (n : ℕ) (j : A) : MapsTo (c.arm n j) K K :=
  ((c.d.forward c.i).iterate n).comp (c.d.forward j)

theorem analytic (n : ℕ) (j : A) : AnalyticOnNhd ℂ (c.arm n j) Δ :=
  ((open_regular c.family c.i).iterates n).analytic.comp (c.family.letter j).hol
    (c.family.letter j).maps

theorem linear (hz : z ∈ Δ) : twist c.H (f c.i) z = c.multiplier := by
  have near : c.H ∘ f c.i =ᶠ[𝓝 z] fun y => c.multiplier * c.H y :=
    (c.family.op.eventually_mem hz).mono c.coord.equation
  rw [twist,near.deriv_eq,((c.coord.analytic _ hz).differentiableAt.hasDerivAt.const_mul
    c.multiplier).deriv,mul_div_cancel_right₀ _ (c.coord.regular _ hz)]

theorem rule (n : ℕ) (j : A) (hz : z ∈ Δ) :
    deriv c.H (c.arm n j z) * deriv (c.arm n j) z =
      c.multiplier^n * (twist c.H (f j) z * deriv c.H z) := by
  have near : c.H ∘ c.arm n j =ᶠ[𝓝 z] fun y => c.multiplier^n * (c.H ∘ f j) y :=
    (c.family.op.eventually_mem hz).mono fun _ hy => coordinate_orbit
      (c.family.letter c.i).maps ((c.family.letter j).maps hy) c.coord.equation n
  have an := c.coord.analytic.comp (c.family.letter j).hol (c.family.letter j).maps
  rw [← deriv_comp _ (c.coord.analytic _ (c.stays n j hz)).differentiableAt
    (c.analytic n j z hz).differentiableAt,near.deriv_eq,
    ((an z hz).differentiableAt.hasDerivAt.const_mul (c.multiplier^n)).deriv,
    twist,div_mul_cancel₀ _ (c.coord.regular _ hz)]

end Reference

end CutOverlaps.History.Plane
