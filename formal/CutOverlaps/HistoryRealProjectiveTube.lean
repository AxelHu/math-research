import CutOverlaps.HistoryGuardProjective
import CutOverlaps.HistoryMarkerReal
import CutOverlaps.HistoryCenter
import CutOverlaps.PairOpenAxis

/-! The interval can touch both endpoints. Strict shrinkage of a
complex tube nevertheless gives relatively compact images, and
the full real part of that tube is a regular invariant curve. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

open AnalyticOverlaps.Field

def base : Set ℂ := Lift.line unitInterval

theorem real_mem {x : ℝ} (hx : x ∈ unitInterval) : (x : ℂ) ∈ base :=
  mem_image_of_mem _ hx

theorem live : base.Nonempty := ⟨_,real_mem (show (0:ℝ) ∈ unitInterval from ⟨le_rfl,zero_le_one⟩)⟩

theorem solid : IsCompact base := Lift.line_compact isCompact_Icc

theorem inner {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (m : MapsTo g base base)
    (h : TubeBranch (thickening r base) g) :
    IsCompact (closure (g '' thickening r base)) ∧
      closure (g '' thickening r base) ⊆ thickening r base := by
  obtain ⟨a,pa,sm,lip⟩ := h.upper
  have sub : g '' thickening r base ⊆ cthickening (a*r) base := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,close⟩ := mem_thickening_iff.mp hx
    apply mem_cthickening_of_dist_le _ _ _ _ (m hy)
    rw [dist_eq_norm] at close ⊢
    exact (lip _ hx _ (self_subset_thickening hr _ hy)).trans
      (mul_le_mul_of_nonneg_left close.le pa.le)
  have inside := closure_minimal sub isClosed_cthickening
  exact ⟨solid.cthickening.of_isClosed_subset isClosed_closure inside,
    inside.trans (cthickening_subset_thickening' hr (mul_lt_of_lt_one_left hr sm) _)⟩

theorem axis (sub : base ⊆ Ω) (op : IsOpen Ω) (h : ∀ a, TubeBranch Ω (f a)) :
    Shape Ω f 1 := by
  obtain ⟨z,hz⟩ := live
  let Γ := Ω ∩ {z : ℂ | z.im = 0}
  have closed : IsOpen (Ω \ Γ) := by
    have e : Ω \ Γ = Ω \ {z : ℂ | z.im = 0} := by unfold Γ; ext; simp
    rw [e]
    exact op.sdiff (isClosed_eq Complex.continuous_im continuous_const)
  refine Or.inl ⟨rfl,Γ,⟨z,sub hz,Lift.line_real _ hz⟩,inter_subset_left,closed,regular_axis op,?_⟩
  rintro _ ⟨i,rfl⟩ x ⟨hx,hit⟩
  have real : (x.re : ℂ) = x := ofReal_re_of_im hit
  exact ⟨(h i).maps hx,by simpa only [real] using (h i).real x.re (by rwa [real])⟩

end CutOverlaps.History.Sets.IntervalCase
