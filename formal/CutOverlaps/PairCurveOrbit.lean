import CutOverlaps.PairCurveModel

/-! Testing on one orbit avoids any topological requirement on
the invariant real slice beyond the local coordinate at the test
point. The identity theorem is used on the connected plane domain. -/

noncomputable section
open Set Filter Topology Function RealMultipliers
namespace CutOverlaps.Curve.Model

variable {A : Type*} {Ω : Set ℂ} {f : A → ℂ → ℂ} (m : Model Ω f)

include m in
theorem affine_of_flat (i : A)
    (flat : ∀ z ∈ Ω, deriv (deriv (f i)) z = 0) :
    ∃ a b : ℂ, ∀ z ∈ Ω, f i z = a*z+b := by
  let a := deriv (f i) 0
  have an := (m.family.letter i).hol
  have const (z : ℂ) (hz : z ∈ Ω) : deriv (f i) z = a :=
    m.family.op.is_const_of_deriv_eq_zero m.family.conn.isPreconnected
      an.deriv.differentiableOn flat hz m.center
  let g := fun z => f i z - a*z
  have zero (z : ℂ) (hz : z ∈ Ω) : HasDerivAt g 0 z := by
    have key := (an _ hz).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul a)
    rwa [const z hz,mul_one,sub_self] at key
  have diff : DifferentiableOn ℂ g Ω :=
    fun _ hz => (zero _ hz).differentiableAt.differentiableWithinAt
  refine ⟨a,f i 0,fun z hz => ?_⟩
  have value := m.family.op.is_const_of_deriv_eq_zero m.family.conn.isPreconnected
    diff (fun _ ht => (zero _ ht).deriv) hz m.center
  unfold g at value
  rw [mul_zero,sub_zero] at value
  exact (sub_eq_iff_eq_add.mp value).trans (add_comm _ _)

theorem approach {x : ℂ} (hx : x ∈ Ω) (ne : x ≠ 0) :
    Tendsto (fun n : ℕ => (f m.ref)^[n] x) atTop (𝓝[≠] (0:ℂ)) := by
  have small : ‖(m.ratio:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact m.size.2
  have dec := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const x
  rw [zero_mul] at dec
  refine tendsto_nhdsWithin_iff.mpr ⟨dec.congr fun n => (m.powers n x hx).symm,?_⟩
  refine Eventually.of_forall fun n => ?_
  rw [m.powers n x hx]
  exact mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (abs_pos.mp m.size.1))) ne

theorem hit {j : A} (moves : f j 0 ≠ 0) :
    ∃ i, ∃ n : ℕ, deriv (deriv (f i)) ((f m.ref)^[n] (f j 0)) ≠ 0 := by
  by_contra! miss
  have orbit := m.approach ((m.family.letter j).maps m.center) moves
  apply m.bent
  intro i
  have many : ∃ᶠ t in 𝓝[≠] (0:ℂ), deriv (deriv (f i)) t = 0 := by
    intro avoid
    obtain ⟨n,hn⟩ := (orbit.eventually avoid).exists
    exact hn (miss i n)
  have zero := (m.family.letter i).hol.deriv.deriv.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0:ℂ))) m.family.conn.isPreconnected m.center many
  exact m.affine_of_flat i (fun _ hz => zero hz)

end CutOverlaps.Curve.Model
