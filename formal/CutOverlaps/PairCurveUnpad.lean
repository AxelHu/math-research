import CutOverlaps.PairCurvePadding

/-! A fractional linear formula on a linearly compressed copy of
the domain extends after removing the compression. The same local
identity principle prevents a padded comparison from disappearing. -/

noncomputable section
open Set Metric Filter Topology Function HolomorphicOverlaps AnalyticOverlaps.Field
namespace CutOverlaps.Curve.Padding

variable {A : Type*} {U : Set ℂ} {f : A → ℂ → ℂ} (t : Padding U f)

theorem at_zero {P : ℂ → Prop}
    (test : ∀ z ∈ U, P ((t.a:ℂ)^t.n*z)) : ∀ᶠ z in 𝓝 (0:ℂ), P z := by
  have nz := pow_ne_zero t.n (Complex.ofReal_ne_zero.mpr (abs_pos.mp t.size.1))
  have small : Tendsto (fun z : ℂ => z / (t.a:ℂ)^t.n) (𝓝 0) (𝓝 0) := by
    simpa only [zero_div] using
      ((tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)).div_const ((t.a:ℂ)^t.n))
  filter_upwards [small.eventually (t.op.eventually_mem t.zero)] with z hz
  simpa only [mul_div_cancel₀ _ nz] using test _ hz

theorem distinct {p q : List A} {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (sub : K ⊆ U) (ne : ¬ EqOn (word f p) (word f q) K) :
    ¬ EqOn (word f (t.pad p)) (word f (t.pad q)) (closedBall 0 r) := by
  intro eq
  apply ne
  have agree : EqOn (word f (t.pad p)) (word f (t.pad q)) U := by
    apply (t.branch p).analytic.eqOn_of_preconnected_of_eventuallyEq
      (t.branch q).analytic t.conn t.zero
    filter_upwards [closedBall_mem_nhds (0:ℂ) hr] with z hz
    exact eq hz
  apply EqOn.mono sub
  apply (Regular.words t.letters p).analytic.eqOn_of_preconnected_of_eventuallyEq
    (Regular.words t.letters q).analytic t.conn t.zero
  apply t.at_zero
  intro z hz
  rw [←t.value _ hz,←t.value _ hz]
  exact agree hz

theorem unpad (i : A) (proj : ProjectiveOn U (t.letter i)) :
    ProjectiveOn U (f i) := by
  obtain ⟨a,b,c,d,det,rule⟩ := proj
  let s : ℝ := t.a ^ t.n
  have nz : s ≠ 0 := pow_ne_zero t.n (abs_pos.mp t.size.1)
  have determinant : a*(d*s)-(b*s)*c ≠ 0 := by
    rw [show a*(d*s)-(b*s)*c = (a*d-b*c)*s by ring]
    exact mul_ne_zero det nz
  let F := fun z : ℂ => f i z * ((c:ℂ)*z+(↑(d*s):ℂ))
  let G := fun z : ℂ => (a:ℂ)*z+(↑(b*s):ℂ)
  have ana : AnalyticOnNhd ℂ F U := (t.letters i).analytic.mul
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const)
  have ang : AnalyticOnNhd ℂ G U :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const
  have eq : EqOn F G U := by
    apply ana.eqOn_of_preconnected_of_eventuallyEq ang t.conn t.zero
    apply t.at_zero
    intro z hz
    have h := (eq_div_iff (rule z hz).1).mp (rule z hz).2
    rw [letter,t.value _ hz] at h
    change f i ((t.a:ℂ)^t.n*z) * _ = _ at h
    unfold F G s
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow]
    linear_combination (t.a:ℂ)^t.n * h
  refine ⟨a,b*s,c,d*s,determinant,?_⟩
  intro z hz
  have h := eq hz
  unfold F G at h
  have live : (c:ℂ)*z+(↑(d*s):ℂ) ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at h
    apply determinant
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub,Complex.ofReal_mul a (d*s),Complex.ofReal_mul (b*s) c,Complex.ofReal_zero]
    linear_combination (a:ℂ)*bad+(c:ℂ)*h
  exact ⟨live,(eq_div_iff live).mpr h⟩

end CutOverlaps.Curve.Padding