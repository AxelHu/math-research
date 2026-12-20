import RealMultipliers.Derivatives
import Mathlib.Analysis.Complex.RealDeriv

/-! Extend reality from the orbit to every selected component of a real slice. -/
noncomputable section
open Filter Set Topology Function

namespace RealMultipliers

def point (d : ℂ) (t : ℝ) : ℂ := (t : ℂ) / d
def coord (d z : ℂ) : ℝ := (d * z).re

def slice (U : Set ℂ) (d : ℂ) : Set ℝ := point d ⁻¹' U

/-- A component is selected precisely when it meets the orbit. -/
def selected (U : Set ℂ) (S : Set (ℂ → ℂ)) (d : ℂ) : Set ℝ :=
  {t | ∃ z ∈ orbit S, t ∈ connectedComponentIn (slice U d) (coord d z)}

variable {U : Set ℂ} {S : Set (ℂ → ℂ)} {d : ℂ}

theorem point_coord (hd : d ≠ 0) {z : ℂ} (hz : (d * z).im = 0) :
    point d (coord d z) = z := by
  unfold point coord
  rw [ofReal_re_of_im hz, mul_div_cancel_left₀ _ hd]

theorem coord_point (hd : d ≠ 0) (t : ℝ) : coord d (point d t) = t := by
  unfold coord point
  rw [mul_div_cancel₀ _ hd, Complex.ofReal_re]

theorem analytic_real {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℝ f z := by
  refine @AnalyticAt.restrictScalars ℝ _ ℂ ℂ _ _ _ _ ℂ _ _ _ ?_ _ ?_ f z h
  all_goals
    refine ⟨fun r x y => ?_⟩
    change (r • x) * y = r • (x * y)
    rw [Complex.real_smul, Complex.real_smul, mul_assoc]

theorem analytic_point (d : ℂ) (t : ℝ) : AnalyticAt ℝ (point d) t :=
  (Complex.ofRealCLM.analyticAt t).div_const

theorem deriv_point (d : ℂ) (t : ℝ) : HasDerivAt (point d) (1 / d) t :=
  ((hasDerivAt_id' (t : ℂ)).div_const d).comp_ofReal

theorem continuous_coord (d : ℂ) : Continuous (coord d) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

theorem open_slice (hU : IsOpen U) (d : ℂ) : IsOpen (slice U d) :=
  hU.preimage (continuous_iff_continuousAt.mpr fun t => (analytic_point d t).continuousAt)

theorem selected_subset : selected U S d ⊆ slice U d := by
  rintro t ⟨z, _, ht⟩
  exact connectedComponentIn_subset _ _ ht

theorem open_selected (hU : IsOpen U) : IsOpen (selected U S d) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨z, hz, ht⟩
  exact mem_of_superset ((open_slice hU d).connectedComponentIn.mem_nhds ht)
    (fun _ hs => ⟨z, hz, hs⟩)

theorem open_omitted (hU : IsOpen U) : IsOpen (slice U d \ selected U S d) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨ht, hn⟩
  refine mem_of_superset (connectedComponentIn_mem_nhds
    ((open_slice hU d).mem_nhds ht)) (fun s hs => ⟨connectedComponentIn_subset _ _ hs, ?_⟩)
  rintro ⟨z, hz, hsz⟩
  apply hn
  refine ⟨z, hz, ?_⟩
  rw [connectedComponentIn_eq hsz, ← connectedComponentIn_eq hs]
  exact mem_connectedComponentIn ht

namespace Normalized

variable {a : ℝ} (H : Normalized U S a) (hd : d ≠ 0)
  (line : ∀ z ∈ orbit S, (d * z).im = 0)
include H hd line

theorem orbit_param {z : ℂ} (hz : z ∈ orbit S) : coord d z ∈ selected U S d := by
  refine ⟨z, hz, mem_connectedComponentIn ?_⟩
  change point d (coord d z) ∈ U
  rw [point_coord hd (line z hz)]
  exact H.orbit_subset hz

theorem real_on_component {z : ℂ} (hz : z ∈ orbit S) {g : ℂ → ℂ} (hg : g ∈ S) :
    ∀ t ∈ connectedComponentIn (slice U d) (coord d z), (d * g (point d t)).im = 0 := by
  let F : ℝ → ℝ := fun t => (d * g (point d t)).im
  have han : AnalyticOnNhd ℝ F (connectedComponentIn (slice U d) (coord d z)) := by
    intro t ht
    have hgt := analytic_real (H.hol hg (point d t) (connectedComponentIn_subset (slice U d) _ ht))
    have ha : AnalyticAt ℝ (fun s => d * g (point d s)) t :=
      analyticAt_const.mul (hgt.comp (analytic_point d t))
    exact (Complex.imCLM.analyticAt _).comp ha
  have hc := H.orbit_param hd line hz
  have hfreq : ∃ᶠ s in 𝓝[≠] (coord d z), F s = 0 := by
    intro hfalse
    rw [eventually_nhdsWithin_iff] at hfalse
    have hne := ((continuous_coord d).continuousAt (x := z)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ))
    apply H.accumulates hz
    filter_upwards [hne.eventually hfalse, self_mem_nhdsWithin] with w hw hn ho
    have hwc := point_coord hd (line _ ho)
    have hcz := point_coord hd (line _ hz)
    apply hw (fun he => hn (hwc.symm.trans ((congrArg (point d) he).trans hcz)))
    unfold F
    rw [hwc]
    exact line _ (H.preserves hg ho)
  exact fun _ ht => han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_connectedComponentIn (mem_connectedComponentIn (selected_subset hc))
      hfreq ht

theorem maps_selected {g : ℂ → ℂ} (hg : g ∈ S) :
    MapsTo g (point d '' selected U S d) (point d '' selected U S d) := by
  rintro _ ⟨t, ⟨z, hz, ht⟩, rfl⟩
  let C := connectedComponentIn (slice U d) (coord d z)
  let F : ℝ → ℝ := fun s => coord d (g (point d s))
  have hF : ContinuousOn F C := by
    intro s hs
    exact (((continuous_coord d).continuousAt.comp
      (H.hol hg (point d s) (connectedComponentIn_subset (slice U d) _ hs)).continuousAt).comp
        (analytic_point d s).continuousAt).continuousWithinAt
  have hmap : F '' C ⊆ slice U d := by
    rintro _ ⟨s, hs, rfl⟩
    change point d (coord d (g (point d s))) ∈ U
    rw [point_coord hd (H.real_on_component hd line hz hg s hs)]
    exact H.maps hg (connectedComponentIn_subset (slice U d) _ hs)
  have hbase : coord d (g z) ∈ F '' C := by
    refine ⟨coord d z, mem_connectedComponentIn
      (selected_subset (H.orbit_param hd line hz)), ?_⟩
    unfold F
    rw [point_coord hd (line _ hz)]
  refine ⟨F t, ⟨g z, H.preserves hg hz, ?_⟩, point_coord hd
    (H.real_on_component hd line hz hg t ht)⟩
  exact (isPreconnected_connectedComponentIn.image F hF).subset_connectedComponentIn
    hbase hmap ⟨t, ht, rfl⟩

end Normalized
end RealMultipliers
