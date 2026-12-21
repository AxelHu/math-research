import CutOverlaps.LiftSeries

/-! A patching argument for disks with centers on the real
line. A nonempty overlap contains a real interval, and the
analytic identities there determine the whole overlap. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Lift

theorem often {f g : ℂ → ℂ} {x : ℝ}
    (eq : ∀ᶠ y : ℝ in 𝓝 x, f y = g y) :
    ∃ᶠ z in 𝓝[≠] (x:ℂ), f z = g z := by
  have t : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun e => hy (Complex.ofReal_injective e)
  exact t.frequently (eq.filter_mono nhdsWithin_le_nhds).frequently

theorem shadow {x : ℝ} {z : ℂ} {r : ℝ} (h : z ∈ ball (x:ℂ) r) :
    (z.re:ℂ) ∈ ball (x:ℂ) r := by
  rw [mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
  have e := Complex.abs_re_le_norm (z - x)
  rw [Complex.sub_re,Complex.ofReal_re] at e
  exact e.trans_lt (by rw [←dist_eq_norm]; exact mem_ball.mp h)

theorem compatible {x y : ℝ} {r s : ℝ} {z : ℂ} {f : ℝ → ℝ} {g h : ℂ → ℂ}
    (ag : AnalyticOnNhd ℂ g (ball (x:ℂ) r)) (ah : AnalyticOnNhd ℂ h (ball (y:ℂ) s))
    (eg : ∀ t : ℝ, (t:ℂ) ∈ ball (x:ℂ) r → g t = (f t:ℂ))
    (eh : ∀ t : ℝ, (t:ℂ) ∈ ball (y:ℂ) s → h t = (f t:ℂ))
    (hx : z ∈ ball (x:ℂ) r) (hy : z ∈ ball (y:ℂ) s) :
    g z = h z := by
  let U := ball (x:ℂ) r ∩ ball (y:ℂ) s
  have live : (z.re:ℂ) ∈ U := ⟨shadow hx,shadow hy⟩
  have conn : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  refine (ag.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    (ah.mono inter_subset_right) conn live (often ?_) (show z ∈ U from ⟨hx,hy⟩)
  have read : ∀ᶠ t : ℝ in 𝓝 z.re, (t:ℂ) ∈ U :=
    (Complex.continuous_ofReal.tendsto z.re) ((isOpen_ball.inter isOpen_ball).mem_nhds live)
  exact read.mono fun t ht => (eg t ht.1).trans (eh t ht.2).symm

theorem germ_union {f : ℝ → ℝ} {I : Set ℝ} (smooth : AnalyticOnNhd ℝ f I) :
    ∃ g : ℂ → ℂ, ∀ x ∈ I, AnalyticAt ℂ g (x:ℂ) ∧
      (∀ᶠ y : ℝ in 𝓝 x, g y = (f y:ℂ)) := by
  classical
  choose r h pos hol agree using fun x : I => local_disk (smooth x x.property)
  let active := fun z : ℂ => ∃ x : I, z ∈ ball ((x:ℝ):ℂ) (r x)
  let g := fun z : ℂ => if a : active z then h a.choose z else 0
  have same (x : I) (z : ℂ) (hz : z ∈ ball ((x:ℝ):ℂ) (r x)) : g z = h x z := by
    have a : active z := ⟨x,hz⟩
    rw [show g z = h a.choose z from dif_pos a]
    exact compatible (hol _) (hol x) (agree _) (agree x) a.choose_spec hz
  refine ⟨g,?_⟩
  intro y hy
  let x : I := ⟨y,hy⟩
  have near : ∀ᶠ z in 𝓝 (y:ℂ), z ∈ ball ((x:ℝ):ℂ) (r x) := ball_mem_nhds _ (pos x)
  refine ⟨(hol x _ (mem_ball_self (pos x))).congr (near.mono fun z hz => (same x z hz).symm),?_⟩
  exact ((Complex.continuous_ofReal.tendsto y).eventually near).mono fun t ht =>
    (same x _ ht).trans (agree x t ht)

theorem lift {f : ℝ → ℝ} {I : Set ℝ} (smooth : AnalyticOnNhd ℝ f I) :
    ∃ g : ℂ → ℂ, ∀ x ∈ I, AnalyticAt ℂ g (x:ℂ) ∧
      g x = (f x:ℂ) ∧ deriv g (x:ℂ) = Complex.ofReal (deriv f x) := by
  obtain ⟨g,hg⟩ := germ_union smooth
  refine ⟨g,?_⟩
  intro x hx
  obtain ⟨ag,eq⟩ := hg x hx
  have realD := (smooth x hx).differentiableAt.hasDerivAt.ofReal_comp
  have complexD := ag.differentiableAt.hasDerivAt.comp_ofReal
  exact ⟨ag,eq.self_of_nhds,complexD.unique (realD.congr_of_eventuallyEq eq)⟩

end CutOverlaps.Lift
