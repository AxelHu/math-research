import CutOverlaps.HistoryRechart
import CutOverlaps.RegularSystem

/-! Construct two nested invariant domains simultaneously. The outer
pair supports inverse branches and the inner pair supports the
analytic history estimate. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} [Finite ι] {i : ι} {Ω Δ S K E : Set ℂ}
    {φ : ι → ℂ → ℂ} {H : ℂ → ℂ} {p q : ℕ → List ι} {e : ℕ → ℝ}
    {C a b d s : ℝ}

theorem uniform_shrink (i : ι) (tube : ∀ j, TubeBranch S (φ j)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ j, ∀ x ∈ S, ∀ y ∈ S,
      dist (φ j x) (φ j y) ≤ ρ * dist x y := by
  letI := Fintype.ofFinite ι
  choose ρ hp hρ law using fun j => (tube j).upper
  obtain ⟨j,_,hi⟩ := Finset.exists_max_image Finset.univ ρ ⟨i,Finset.mem_univ _⟩
  refine ⟨ρ j,hp j,hρ j,?_⟩
  intro k x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (law k x hx y hy).trans
    (mul_le_mul_of_nonneg_right (hi k (Finset.mem_univ _)) (norm_nonneg _))

theorem nested (i : ι) (tube : ∀ j, TubeBranch S (φ j)) (openS : IsOpen S)
    (compact : IsCompact K) (convex : Convex ℝ K) (inner : K ⊆ S)
    (inv : ∀ j, MapsTo (φ j) K K) :
    ∃ d > 0, ∃ Ω U V, IsCompact U ∧ IsPreconnected U ∧
      K ⊆ Ω ∧ IsPreconnected Ω ∧ Neighborhood Ω (thickening d K) φ ∧
      IsCompact (closure (thickening d K)) ∧ closure (thickening d K) ⊆ S ∧
      thickening d K ⊆ U ∧ Components.RegularSystem φ U V := by
  obtain ⟨ρ,hρ,hρ',bound⟩ := uniform_shrink i tube
  obtain ⟨v,hv,wide⟩ := compact.exists_cthickening_subset_open openS inner
  have contract (t : ℝ) (ht : 0 < t) (h : t ≤ v) :
      ∃ u : ℝ, 0 < u ∧ u < t ∧
        ∀ j, MapsTo (φ j) (cthickening t K) (thickening u K) := by
    have local_step : ρ * t < t := mul_lt_of_lt_one_left ht hρ'
    obtain ⟨w,hw,hw'⟩ := exists_between local_step
    refine ⟨w,lt_trans (mul_pos hρ ht) hw,hw',?_⟩
    intro j x hx
    have hx' : x ∈ ⋃ y ∈ K, closedBall y t := by
      rw [←compact.cthickening_eq_biUnion_closedBall ht.le]
      exact hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx'
    refine mem_thickening_iff.mpr ⟨φ j y,inv j hy,?_⟩
    exact (bound j x (wide (cthickening_mono h _ hx)) y (inner hy)).trans_lt
      ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hxy) hρ.le).trans_lt hw)
  obtain ⟨u,hu,hu',outer⟩ := contract v hv le_rfl
  obtain ⟨w,hw,hw',inside⟩ := contract u hu hu'.le
  have sub : cthickening u K ⊆ S := (cthickening_mono hu'.le K).trans wide
  have sub' := (thickening_subset_cthickening u K).trans sub
  have image (j) := (inside j).mono_left (thickening_subset_cthickening u K)
  have small := thickening_mono hw'.le K
  have domain : Neighborhood (thickening w K) (thickening u K) φ := by
    refine ⟨isOpen_thickening,compact.isBounded.thickening.isCompact_closure,
      isOpen_thickening,(convex.thickening _).isPreconnected,
      (closure_thickening_subset_cthickening _ _).trans
        (cthickening_subset_thickening' hu hw' _),?_,fun j => (tube j).injective.mono sub',image⟩
    exact fun j => ⟨(tube j).analytic.mono sub',(image j).mono_right small,
      fun z hz => (tube j).noncritical z (sub' hz)⟩
  have core := (cthickening_subset_thickening' hv hu' K).trans
    (thickening_subset_interior_cthickening _ _)
  refine ⟨u,hu,thickening w K,cthickening u K,cthickening v K,compact.cthickening,
    (convex.cthickening _).isPreconnected,self_subset_thickening hw _,
    (convex.thickening _).isPreconnected,domain,compact.isBounded.thickening.isCompact_closure,
    (closure_thickening_subset_cthickening _ _).trans sub,thickening_subset_cthickening _ _,?_⟩
  exact Components.RegularSystem.analytic compact.cthickening core
    (fun j => (outer j).mono_right (thickening_subset_cthickening _ _))
    (fun j x hx y hy ne => (bound j x (wide hx) y (wide hy)).trans_lt
      (mul_lt_of_lt_one_left (dist_pos.mpr ne) hρ'))
    (fun j => (tube j).injective.mono wide) (fun j => (tube j).analytic.mono wide)
    (fun j z hz => (tube j).noncritical z (wide hz))

end CutOverlaps.History
