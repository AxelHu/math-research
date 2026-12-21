import CutOverlaps.FieldSystems
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-! On a compact real interval the original derivative
inequalities and forward inclusion provide all the generator
conditions on a single larger interval. -/

noncomputable section
open Set Filter Metric Topology
namespace CutOverlaps.Components

variable {I : Set ℝ} {f : ℝ → ℝ}

theorem real_pair (interval : Convex ℝ I) (smooth : AnalyticOnNhd ℝ f I)
    (nz : ∀ x ∈ I, deriv f x ≠ 0) (small : ∀ x ∈ I, |deriv f x| < 1)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (lt : x < y) :
    f x ≠ f y ∧ dist (f x) (f y) < dist x y := by
  have sub : Icc x y ⊆ I := interval.ordConnected.out hx hy
  obtain ⟨z,hz,slope⟩ := exists_deriv_eq_slope f lt
    (fun _ h => (smooth _ (sub h)).continuousAt.continuousWithinAt)
    (fun _ h => (smooth _ (sub (Ioo_subset_Icc_self h))).differentiableAt.differentiableWithinAt)
  have mem := sub (Ioo_subset_Icc_self hz)
  constructor
  · intro eq
    exact nz z mem (by rw [slope,eq,sub_self,zero_div])
  have bound := small z mem
  rw [slope,abs_div] at bound
  rw [dist_comm,dist_comm x,Real.dist_eq,Real.dist_eq]
  exact (div_lt_one (abs_pos.mpr (sub_ne_zero.mpr lt.ne'))).mp bound

theorem interval_enlargement {A : Type*} [Finite A] {g : A → ℝ → ℝ}
    (compact : IsCompact I) (interval : Convex ℝ I)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (smooth : ∀ a, AnalyticOnNhd ℝ (g a) I)
    (nz : ∀ a, ∀ x ∈ I, deriv (g a) x ≠ 0)
    (small : ∀ a, ∀ x ∈ I, |deriv (g a) x| < 1) :
    ∃ J, RegularSystem g I J := by
  let E := {x | ∀ a, AnalyticAt ℝ (g a) x ∧ deriv (g a) x ≠ 0 ∧
    |deriv (g a) x| < 1 ∧ g a x ∈ I}
  have near : I ⊆ interior E := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    refine eventually_all.mpr fun a => ?_
    have d := smooth a x hx
    exact d.eventually_analyticAt.and
      ((d.deriv.continuousAt.eventually_ne (nz a x hx)).and
        ((d.deriv.continuousAt.abs.eventually (gt_mem_nhds (small a x hx))).and
          (d.continuousAt (mem_interior_iff_mem_nhds.mp (forward a hx)))))
  obtain ⟨r,hr,valid⟩ := compact.exists_cthickening_subset_open isOpen_interior near
  let J := cthickening r I
  have all : J ⊆ E := valid.trans interior_subset
  have pair (a : A) (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) (ne : x ≠ y) :
      g a x ≠ g a y ∧ dist (g a x) (g a y) < dist x y := by
    have ordered {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (lt : u < v) := real_pair (interval.cthickening r)
      (f := g a) (fun z h => (all h a).1)
      (fun z h => (all h a).2.1) (fun z h => (all h a).2.2.1) hu hv lt
    rcases ne.lt_or_gt with lt|gt
    · exact ordered hx hy lt
    have b := ordered hy hx gt
    rw [dist_comm,dist_comm x]
    exact ⟨b.1.symm,b.2⟩
  exact ⟨J,compact.cthickening,(self_subset_thickening hr I).trans
    (thickening_subset_interior_cthickening _ _),fun a _ h => (all h a).2.2.2,
    fun a x hx y hy ne => (pair a x hx y hy ne).2,
    fun a x hx y hy eq => Classical.byContradiction fun ne => (pair a x hx y hy ne).1 eq,
    fun a x hx => ⟨_,(all hx a).2.1,(all hx a).1.hasStrictDerivAt⟩⟩

end CutOverlaps.Components
