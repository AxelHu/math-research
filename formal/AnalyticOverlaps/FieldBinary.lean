import AnalyticOverlaps.FieldOriginal
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Two separated generators followed by common linear prefixes

Only one generator needs to fix the origin. When the other does not,
their images of a sufficiently small disk are separated. A common
outer linear word then sends both images back into that disk.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

lemma LowerOn.slope_bound {Ω : Set ℂ} {F : ℂ → ℂ} {κ : ℝ}
    (h : LowerOn Ω F κ) (ho : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω)
    (hd : DifferentiableAt ℂ F z) : κ ≤ ‖deriv F z‖ := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope.norm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz),
    self_mem_nhdsWithin] with y hy hne
  have hp : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [slope_def_field, norm_div, le_div_iff₀ hp]
  exact h y hy z hz

lemma binary_bound {K : Set ℂ} (hK : IsCompact K)
    (F : Bool → ℂ → ℂ) (hF : ∀ b, ContinuousOn (F b) K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b, ∀ z ∈ K, ‖F b z‖ ≤ M := by
  obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn (hF false)
  obtain ⟨N, hn⟩ := hK.exists_bound_of_continuousOn (hF true)
  refine ⟨max 0 (max M N), le_max_left _ _, ?_⟩
  rintro (_|_) z hz
  · exact (hm z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hn z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω : Set ℂ} {r₀ r a d : ℝ} {i j : ι}

def letter (i j : ι) (b : Bool) := if b then j else i

def twoWords (i j : ι) (k : ℕ) (b : Bool) := letter i j b :: List.replicate k i

lemma twoWords_length (k : ℕ) (b : Bool) : (twoWords i j k b).length = k + 1 := by
  simp [twoWords]

theorem separated_disk (hφ : ∀ i, Branch Ω (φ i))
    (h₀ : (0 : ℂ) ∈ Ω) (hr : 0 < r₀) (hne : φ i 0 ≠ φ j 0) :
    ∃ r d : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < d ∧
      ∀ b c : Bool, b ≠ c → ∀ x ∈ closedBall (0 : ℂ) r,
        ∀ y ∈ closedBall (0 : ℂ) r, d ≤ dist (φ (letter i j b) x) (φ (letter i j c) y) := by
  have hp := dist_pos.mpr hne
  let η := dist (φ i 0) (φ j 0) / 4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s, hs, hs'⟩ := Metric.continuousAt_iff.mp
    ((hφ i).analytic _ h₀).continuousAt η hη
  obtain ⟨t, ht, ht'⟩ := Metric.continuousAt_iff.mp
    ((hφ j).analytic _ h₀).continuousAt η hη
  let r := min r₀ (min (s / 2) (t / 2))
  have h₁ : r < s := (min_le_of_right_le (min_le_left _ _)).trans_lt (by linarith)
  have h₂ : r < t := (min_le_of_right_le (min_le_right _ _)).trans_lt (by linarith)
  have hsep (x : ℂ) (hx : x ∈ closedBall 0 r) (y : ℂ) (hy : y ∈ closedBall 0 r) :
      2 * η ≤ dist (φ i x) (φ j y) := by
    have hi := hs' ((mem_closedBall.mp hx).trans_lt h₁)
    have hj := ht' ((mem_closedBall.mp hy).trans_lt h₂)
    rw [dist_comm (φ i x) (φ i 0)] at hi
    unfold η at *
    linarith [dist_triangle (φ i 0) (φ i x) (φ j 0),
      dist_triangle (φ i x) (φ j y) (φ j 0)]
  refine ⟨r, 2 * η, by unfold r; positivity, min_le_left _ _, by positivity, ?_⟩
  rintro (_|_) (_|_) hbc x hx y hy
  · exact (hbc rfl).elim
  · exact hsep x hx y hy
  · rw [dist_comm]
    exact hsep y hy x hx
  · exact (hbc rfl).elim

end AnalyticOverlaps.Field
