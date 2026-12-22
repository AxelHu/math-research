import CutOverlaps.HistoryGenerate
import CutOverlaps.HistoryNested
import CutOverlaps.HistoryReal

/-! A Koenigs chart around the entire comparison interval, normalized
at a fixed point in the original observed interval. These two intervals
need not agree. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} [Finite ι] {φ : ι → ℂ → ℂ} {f : ι → ℝ → ℝ}
    {I K : Set ℝ} {l r : ℝ}

theorem shape (hc : IsCompact I) (convex : Convex ℝ I) (inter : (interior I).Nonempty) :
    ∃ l r : ℝ, l < r ∧ I = Icc l r := by
  have eq := eq_Icc_of_connected_compact
    ⟨inter.mono interior_subset,convex.isPreconnected⟩ hc
  refine ⟨sInf I,sSup I,?_,eq⟩
  rw [eq,interior_Icc] at inter
  exact nonempty_Ioo.mp inter

omit [Finite ι] in
theorem interval_branch (trace : Lift.Trace f φ K) (sub : Icc l r ⊆ K)
    (inv : ∀ j, MapsTo (f j) (Icc l r) (Icc l r))
    (bound : ∀ j, ∀ x ∈ K, 0 < |deriv (f j) x| ∧ |deriv (f j) x| < 1) (j : ι) :
    IntervalBranch l r (φ j) := by
  have inside : realInterval l r ⊆ Lift.line K := image_mono sub
  have regular := trace.derivative bound j
  refine ⟨(trace.hol j).mono inside,?_,fun z hz => (regular z (inside hz)).1,
    fun z hz => (regular z (inside hz)).2⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f j x,inv j hx,(trace.eq j x (sub hx)).symm⟩

theorem real_chart (i : ι) (trace : Lift.Trace f φ K)
    (compact : IsCompact I) (convex : Convex ℝ I) (inter : (interior I).Nonempty)
    (ck : IsCompact K) (vk : Convex ℝ K) (inside : I ⊆ K)
    (inv : ∀ j, MapsTo (f j) I I) (forward : ∀ j, MapsTo (f j) K K)
    (bound : ∀ j, ∀ x ∈ K, 0 < |deriv (f j) x| ∧ |deriv (f j) x| < 1) :
    ∃ S H, ∃ b a : ℝ, Lift.line K ⊆ S ∧ Coordinate S H ∧ (∀ j, TubeBranch S (φ j)) ∧
      (b:ℂ) ∈ Lift.line I ∧ H b = 0 ∧ 0 < |a| ∧ |a| < 1 ∧
      ∀ z ∈ S, H (φ i z) = (a:ℂ) * H z := by
  obtain ⟨l,r,hlr,rfl⟩ := shape compact convex inter
  obtain ⟨u,v,huv,rfl⟩ := shape ck vk (inter.mono (interior_mono inside))
  have observed := interval_branch trace inside inv bound i
  have core := interval_branch trace (Subset.refl _) forward bound
  obtain ⟨s,hs,letters⟩ := common_tubes i core huv
  let S := thickening s (realInterval u v)
  have tube := letters s hs le_rfl
  have sub : realInterval u v ⊆ S := self_subset_thickening hs _
  obtain ⟨b,hb,fix⟩ := observed.fixed hlr
  have hb' : (b:ℂ) ∈ S := sub (image_mono inside hb)
  obtain ⟨ρ,hρ,hρ',law⟩ := (tube i).upper
  let a := (deriv (φ i) b).re
  have da : deriv (φ i) b = (a:ℂ) := Complex.ext rfl (observed.real_deriv hlr b hb)
  have mag : ‖deriv (φ i) b‖ = |a| := by rw [da,Complex.norm_real,Real.norm_eq_abs]
  have attract : Attractor S (φ i) b a ρ := by
    refine ⟨isOpen_thickening,(realInterval.compact u v).isBounded.thickening,
      (tube i).analytic,(tube i).maps,hb',fix,da,?_,hρ.le,hρ',?_⟩
    · rw [←da]
      exact observed.regular _ hb
    · intro z hz
      simpa only [fix] using law _ hz _ hb'
  have chart := attract.coordinate ((realInterval.convex u v).thickening s).isPreconnected
    (realInterval.symmetric u v s) (tube i).real (tube i).injective (tube i).noncritical
  exact ⟨S,koenigs (φ i) b a,b,a,sub,chart,tube,hb,attract.coordinate_center,
    mag ▸ norm_pos_iff.mpr (observed.regular _ hb),mag ▸ observed.contracts _ hb,
    fun _ hz => attract.linearizes hz⟩

end CutOverlaps.History
