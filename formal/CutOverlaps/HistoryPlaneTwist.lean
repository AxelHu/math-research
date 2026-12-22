import CutOverlaps.HistoryComplexOpen
import CutOverlaps.PairOpenWords
import HolomorphicOverlaps.PlaneKoenigs

/-! In a linearizing coordinate a nonaffine family has a nonconstant
derivative ratio. A single orbit accumulating at the fixed point
provides a test point at which its derivative is nonzero. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open HolomorphicOverlaps Function

def twist (H F : ℂ → ℂ) (x : ℂ) := deriv (H ∘ F) x / deriv H x

variable (family : RealMultipliers.OpenFamily Δ f) (chart : ConformalMap Δ H)

include family chart

theorem twist_hol (j : A) : AnalyticOnNhd ℂ (twist H (f j)) Δ := by
  have st := family.letter j
  exact (chart.analytic.comp st.hol st.maps).deriv.div chart.analytic.deriv chart.regular

theorem twist_ne (j : A) (hz : z ∈ Δ) : twist H (f j) z ≠ 0 := by
  have st := family.letter j
  exact div_ne_zero (RealMultipliers.no_critical family.op (chart.analytic.comp st.hol st.maps)
    (chart.injective.comp st.inj st.maps) hz) (chart.regular z hz)

theorem twist_linear (j : A) (ho : o ∈ Δ)
    (flat : ∀ x ∈ Δ, deriv (twist H (f j)) x = 0) : LinearIn H (f j) Δ := by
  let a := twist H (f j) o
  have eq (x : ℂ) (hx : x ∈ Δ) : twist H (f j) x = a :=
    family.op.is_const_of_deriv_eq_zero family.conn.isPreconnected
      (twist_hol family chart j).differentiableOn flat hx ho
  let R := fun x => (H ∘ f j) x - a * H x
  have zero (x : ℂ) (hx : x ∈ Δ) : HasDerivAt R 0 x := by
    have rule := (div_eq_iff (chart.regular x hx)).mp (eq x hx)
    have analytic := chart.analytic.comp (family.letter j).hol (family.letter j).maps
    have d := (analytic _ hx).differentiableAt.hasDerivAt.sub
      ((chart.analytic _ hx).differentiableAt.hasDerivAt.const_mul a)
    rwa [rule,sub_self] at d
  have diff : DifferentiableOn ℂ R Δ :=
    fun _ hx => (zero _ hx).differentiableAt.differentiableWithinAt
  refine ⟨a,R o,fun x hx => ?_⟩
  have value := family.op.is_const_of_deriv_eq_zero family.conn.isPreconnected
    diff (fun _ hz => (zero _ hz).deriv) hx ho
  exact (sub_eq_iff_eq_add.mp value).trans (add_comm _ _)

omit chart in
theorem punctured {i : A} (ho : o ∈ Δ) (fix : f i o = o) (hx : x ∈ Δ) (ne : x ≠ o) :
    Tendsto (fun n : ℕ => (f i)^[n] x) atTop (𝓝[≠] o) := by
  obtain ⟨K,compact,sub,maps⟩ := open_trapped family i
  refine tendsto_nhdsWithin_iff.mpr ⟨(open_regular family i).approaches family.op
    family.conn.isPreconnected compact sub maps ho fix hx,?_⟩
  exact Eventually.of_forall fun n eq => ne (((family.letter i).inj.iterate
    (family.letter i).maps n) hx ho (eq.trans (iterate_fixed fix n).symm))

theorem focus {i : A} (ho : o ∈ Δ) (fix : f i o = o)
    (nonlinear : ¬ AffineIn Δ f) {k : A} (move : f k o ≠ o) :
    ∃ j, ∃ n : ℕ, deriv (twist H (f j)) ((f i)^[n] (f k o)) ≠ 0 := by
  by_contra! miss
  have path := punctured family ho fix ((family.letter k).maps ho) move
  apply nonlinear
  refine ⟨H,chart.analytic,chart.injective,fun j => ?_⟩
  have many : ∃ᶠ t in 𝓝[≠] o, deriv (twist H (f j)) t = 0 := by
    intro avoid
    obtain ⟨n,hn⟩ := (path.eventually avoid).exists
    exact hn (miss j n)
  have flat := (twist_hol family chart j).deriv.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0:ℂ))) family.conn.isPreconnected ho many
  exact twist_linear family chart j ho (fun _ hz => flat hz)

end CutOverlaps.History.Plane
