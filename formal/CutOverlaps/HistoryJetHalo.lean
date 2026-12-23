import CutOverlaps.HistoryJetNormalized

/-! A fixed real interval containing both endpoints in its
interior suffices for all inverse branches at the anchor. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open MobiusOverlaps.Cuts Components Distortion

variable {A : Type*} {F : A → ℝ → ℝ} {I : Set ℝ} (d : Data F I)
    (an : ∀ i, AnalyticOnNhd ℝ (F i) I)
open DistinctPressure DistinctPressure.Pressure DistinctPressure.Pressure.Interval TestGeometry
open scoped Pointwise

variable [Fintype A] [Nonempty A] (G : Generators A)
local notation "seg" => Line.segment

def halo (r : ℝ) := Icc (-r) (1+r)

theorem halo_sub {r : ℝ} (hr : 0 ≤ r) : seg ⊆ halo r :=
  Icc_subset_Icc (neg_nonpos.mpr hr) (le_add_of_nonneg_right hr)

theorem around {P : ℝ → Prop} (h : ∀ x ∈ seg, ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ halo r, P x := by
  obtain ⟨u,pu,a⟩ := Metric.mem_nhds_iff.mp
    (show {x | P x} ∈ 𝓝 (0:ℝ) from h 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨v,pv,b⟩ := Metric.mem_nhds_iff.mp
    (show {x | P x} ∈ 𝓝 (1:ℝ) from h 1 ⟨zero_le_one,le_rfl⟩)
  let r := min u v / 2
  have p : 0 < min u v := lt_min pu pv
  have low : r < u := (half_lt_self p).trans_le (min_le_left _ _)
  have high : r < v := (half_lt_self p).trans_le (min_le_right _ _)
  refine ⟨r,half_pos p,?_⟩
  intro x hx
  obtain ⟨left,right⟩ := hx
  rcases le_or_gt 0 x with nn|neg
  · rcases le_or_gt x 1 with unit|big
    · exact (h x ⟨nn,unit⟩).self_of_nhds
    apply b
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr big)]
    linarith
  apply a
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg neg]
  linarith

theorem invariant {r : ℝ} (hr : 0 ≤ r) (fw : MapsTo f seg seg)
    (hol : AnalyticOnNhd ℝ f (halo r))
    (der : ∀ x ∈ halo r, |deriv f x| < 1) : MapsTo f (halo r) (halo r) := by
  intro x hx
  obtain ⟨y,hy,dist⟩ : ∃ y ∈ seg, |x-y| ≤ r := by
    obtain ⟨lo,hi⟩ := hx
    rcases le_or_gt 0 x with nn|neg
    · rcases le_or_gt x 1 with one|big
      · exact ⟨x,⟨nn,one⟩,by simpa using hr⟩
      exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [abs_of_pos (sub_pos.mpr big)]; linarith⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [sub_zero,abs_of_neg neg]; linarith⟩
  obtain ⟨t,ht,eq⟩ := secant hol.differentiableOn (halo_sub hr hy) hx
  have le : |f x - f y| ≤ r := by
    rw [eq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (der _ ht).le).trans dist
  obtain ⟨u,v⟩ := abs_le.mp le
  obtain ⟨lo,hi⟩ := fw hy
  exact ⟨by linarith,by linarith⟩

omit [Nonempty A] in
theorem enlarge (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) seg) :
    ∃ r : ℝ, 0 < r ∧ Nonempty (Data G.map (halo r)) ∧
      ∀ i, AnalyticOnNhd ℝ (G.map i) (halo r) := by
  have near (x) (hx : x ∈ seg) : ∀ᶠ y in 𝓝 x, ∀ i,
      AnalyticAt ℝ (G.map i) y ∧ |deriv (G.map i) y| ∈ Ioo (0:ℝ) 1 := by
    refine eventually_all.mpr fun i => ?_
    have b := (hol i x hx).deriv.continuousAt.abs
    exact (hol i x hx).eventually_analyticAt.and
      (b.eventually (isOpen_Ioo.mem_nhds ((Markers.interval G hol).slope i x hx)))
  obtain ⟨r,hr,h⟩ := around near
  have an (i) : AnalyticOnNhd ℝ (G.map i) (halo r) := fun x hx => (h x hx i).1
  have fw (i) : MapsTo (G.map i) (halo r) (halo r) :=
    invariant hr.le (G.mapsTo i) (an i) (fun x hx => (h x hx i).2.2)
  exact ⟨r,hr,data fw an (fun i x hx => (h x hx i).2),an⟩

end CutOverlaps.History.Jet
