import CutOverlaps.PlaceSelectGuardCompress

/-! Construct the possibly disconnected real invariant neighborhood.
No condition on other components of the intersection with the axis
is required. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

variable [Fintype A] [Nonempty A] {F : RealMultipliers.OpenFamily Ω φ}
    {D : ℝ} {i : A} {q : ℂ} (p : Normal F K D I V i q)

include p

omit [Nonempty A] in
theorem patch (one : D = 1) :
    ∃ U : Set ℂ, IsOpen U ∧ (0:ℂ) ∈ U ∧ U ⊆ I ∧ ∀ j, Branch U (φ j) := by
  obtain ⟨E,op,axis,_,_,stable⟩ := p.axis one
  have openSet := isOpen_interior (s := I) |>.inter (op.preimage Complex.continuous_re)
  have sub : K ⊆ interior I ∩ Complex.re ⁻¹' E := by
    refine subset_inter p.sub ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := axis hz
    exact hx
  obtain ⟨r,hr,room⟩ := p.core.compact.exists_cthickening_subset_open openSet sub
  have close := (thickening_subset_cthickening r K).trans room
  have small : thickening r K ⊆ I := close.trans (inter_subset_left.trans interior_subset)
  have wide := small.trans p.base
  refine ⟨thickening r K,isOpen_thickening,self_subset_thickening hr _ p.zero,small,?_⟩
  intro j
  refine ⟨(F.letter j).hol.mono wide,?_,fun _ hx => F.regular j _ (wide hx),?_⟩
  · intro z hz
    obtain ⟨y,hy,h⟩ := mem_thickening_iff.mp hz
    have hit := p.sys.weak j (p.sys.sub (small hz)) (p.sys.sub (interior_subset (p.sub hy)))
    exact mem_thickening_iff.mpr ⟨φ j y,p.core.forward j hy,hit.trans_lt h⟩
  intro x hx
  obtain ⟨y,_,hy⟩ := stable j (mem_image_of_mem Complex.ofReal (show x ∈ E from (close hx).2))
  rw [←hy,Complex.ofReal_im]

theorem axis_family_exists (one : D = 1) (fail : ¬ ExponentialLower φ I)
    (op : IsOpen Δ) (inside : Δ ⊆ Ω) : AllTraces Δ φ := by
  obtain ⟨U,u,zero,sub,letters⟩ := patch p one
  obtain ⟨r,hr,room⟩ := nhds_basis_closedBall.mem_iff.mp (u.mem_nhds zero)
  have inv (j) : MapsTo (φ j) I I := (p.sys.forward j).mono_left p.sys.sub
  obtain ⟨v,w,h⟩ := fast_of_no_lower p.compact.isBounded inv fail
  obtain ⟨κ,hκ,lower⟩ := uniform_lower p.compact p.conn.nonempty
    (fun j => (F.letter j).hol.mono p.base) (fun j => (F.letter j).inj.mono p.base)
    (fun j _ hx => F.regular j _ (p.base hx)) i
  have lo (j : A) : LowerOn U (φ j) κ :=
    fun _ hx _ hy => lower j _ (sub hx) _ (sub hy)
  have qr : (q.re:ℂ) = q := Complex.ext rfl (p.real one).symm
  have mag : ‖q‖ = |q.re| := by rw [← Real.norm_eq_abs,← Complex.norm_real,qr]
  have ha : 0 < |q.re| := mag ▸ p.pos
  have small : |q.re| < 1 := mag ▸ p.small
  have eq (z) (hz : z ∈ Ω) : φ i z = (q.re:ℂ)*z := by rw [qr,p.rule z hz]
  obtain ⟨j,hj⟩ := F.moves 0 (p.core.sub p.zero)
  obtain ⟨R,hR,bound⟩ := (p.compact.isBounded.subset sub).subset_closedBall_lt 0 (0:ℂ)
  have diff : ∀ᶠ n in atTop, ¬ (AnalyticOverlaps.Field.word φ (v n))
      =ᶠ[𝓝 0] (AnalyticOverlaps.Field.word φ (w n)) := by
    filter_upwards [h.distinct] with n hn germ
    exact hn (((Regular.words (open_regular F) (v n)).analytic.eqOn_of_preconnected_of_eventuallyEq
      (Regular.words (open_regular F) (w n)).analytic F.conn.isPreconnected
      (p.core.sub p.zero) germ).mono p.base)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp h.grows
  obtain ⟨_,_,_,_,_,family⟩ := axis_family u hR bound hr room letters hκ lo
    (fun _ hx => eq _ (p.base (sub hx))) ha small hj h.length diff lim (by
      filter_upwards [h.bound,h.geometric (show 0 < κ * (1/2) by positivity)] with n hn he z hz
      rw [Function.comp_apply,←mul_pow]
      exact (hn _ (sub (room hz))).trans he)
  exact axis_traces F p.bounded eq ha small p.nonprojective u zero (sub.trans p.base)
    letters family op inside

end CutOverlaps.History.Sets.Shield
