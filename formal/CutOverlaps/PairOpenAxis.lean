import CutOverlaps.PairOpenHomotheties

/-! If the centres lie on a line, take the entire intersection
of that line with the coordinate domain. This allows distinct
components of the invariant real-analytic curve. -/

noncomputable section
open Set Filter Topology Function
namespace RealMultipliers

theorem regular_axis {U : Set ℂ} (op : IsOpen U) :
    RegularCurve (U ∩ {z : ℂ | z.im = 0}) := by
  rintro z ⟨hz,real⟩
  have he : (z.re : ℂ) = z := ofReal_re_of_im real
  have near : Complex.ofReal ⁻¹' U ∈ 𝓝 z.re :=
    Complex.continuous_ofReal.continuousAt (op.mem_nhds (by rwa [he]))
  obtain ⟨l,r,mem,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  let V := Complex.re ⁻¹' Ioo l r
  refine ⟨V,l,r,Complex.ofReal,Complex.re,isOpen_Ioo.preimage Complex.continuous_re,
    mem,mem.1.trans mem.2,?_,?_,?_,Complex.continuous_re.continuousOn,?_⟩
  · exact fun t _ => Complex.ofRealCLM.analyticAt t
  · intro t _
    exact (hasDerivAt_id' (t:ℂ)).comp_ofReal.deriv.trans_ne one_ne_zero
  · apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨⟨inside ht,Complex.ofReal_im _⟩,show (t:ℂ).re ∈ Ioo l r by rwa [Complex.ofReal_re]⟩
    rintro y ⟨⟨_,real'⟩,hit⟩
    exact ⟨y.re,hit,ofReal_re_of_im real'⟩
  exact fun _ _ => rfl

namespace RealModel

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}
    (r : RealModel Ω φ) (F : OpenFamily Ω φ)

include F in
theorem curve_of_line (i : ι) {d : ℂ} (nz : d ≠ 0)
    (all : ∀ j, (d * (r.centres j - r.centres i)).im = 0) : InvariantCurve Ω (range φ) := by
  let H := fun z => d * (r.h z - r.centres i)
  have hol : AnalyticOnNhd ℂ H Ω :=
    fun z hz => analyticAt_const.mul ((r.chart.hol _ hz).sub analyticAt_const)
  have inj : InjOn H Ω := fun _ hx _ hy eq =>
    r.chart.left.injOn hx hy (sub_left_inj.mp (mul_left_cancel₀ nz eq))
  have C := OpenFamily.chart F.op hol inj
  let Γ := (H '' Ω) ∩ {z : ℂ | z.im = 0}
  have closed : IsOpen (H '' Ω \ Γ) := by
    have e : H '' Ω \ Γ = H '' Ω \ {z : ℂ | z.im = 0} := by unfold Γ; ext; simp
    rw [e]
    exact C.target.sdiff (isClosed_eq Complex.continuous_im continuous_const)
  refine ⟨Ω ∩ H ⁻¹' Γ,⟨r.p i,r.inside i,C.forward (r.inside i),?_⟩,inter_subset_left,
    C.pull_closed closed,C.pull_regular inter_subset_left (regular_axis C.target),?_⟩
  · change (H (r.p i)).im = 0
    simp [H,centres]
  rintro _ ⟨j,rfl⟩ z ⟨hz,_,hit⟩
  have mem := (F.letter j).maps hz
  refine ⟨mem,C.forward mem,?_⟩
  change (H z).im = 0 at hit
  change (H (φ j z)).im = 0
  have action : H (φ j z) = H (r.p j) + (r.a j:ℂ) * (H z - H (r.p j)) := by
    unfold H
    rw [r.action j z hz]
    ring
  have axis : (H (r.p j)).im = 0 := all j
  rw [action]
  simp [hit,axis]

end RealModel
end RealMultipliers
