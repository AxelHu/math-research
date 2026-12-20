import AnalyticOverlaps.FieldSystemTubes

/-!
# An interval alternative without any coordinate supplied in advance

The same Koenigs map works at every sufficiently small tube radius.
The projective alternative is stated directly as an identity in the
original variable.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*}

/-- Simultaneous real fractional linearity on one open tube. -/
def SimultaneouslyProjective (I : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∃ s > 0, ∃ H : ℂ → ℂ, Coordinate (thickening s I) H ∧
    (∀ j, MapsTo (φ j) (thickening s I) (thickening s I)) ∧
    ∀ j, ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      ∀ z ∈ thickening s I, (c : ℂ) * H z + d ≠ 0 ∧
        H (φ j z) = ((a : ℂ) * H z + b) / ((c : ℂ) * H z + d)

/-- In the second alternative a single coordinate linearizes the
selected letter and supports all polynomial motions. -/
structure IntervalModel (I : Set ℂ) (φ : ι → ℂ → ℂ) (i : ι) (s : ℝ)
    (H : ℂ → ℂ) : Prop where
  radius : 0 < s
  chart : Coordinate (thickening s I) H
  formula : ∃ b a : ℝ, (b : ℂ) ∈ I ∧ φ i b = b ∧ 0 < |a| ∧ |a| < 1 ∧
    H = koenigs (φ i) b a ∧ H b = 0 ∧ deriv H b = 1 ∧
    ∀ z ∈ thickening s I, H (φ i z) = (a : ℂ) * H z
  invariant : ∀ d, 0 < d → d ≤ s → ∀ j, MapsTo (φ j) (thickening d I) (thickening d I)
  all : ∀ d, 0 < d → d < s → PolynomialExecutions (H '' thickening d I)
    (fun j => rechart (thickening s I) H (φ j))

variable {I Ω D : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ} {d s : ℝ}

lemma Coordinate.restrict (h : Coordinate Ω H) (hd : D ⊆ Ω) (ho : IsOpen D) :
    Coordinate D H :=
  ⟨ho, h.analytic.mono hd, fun _ hz => h.regular _ (hd hz), h.injective.mono hd,
    fun _ hz => h.real _ (hd hz), fun _ hz => h.reflects _ (hd hz)⟩

lemma InCoordinate.executions (h : InCoordinate φ Ω (thickening d I) H)
    (hd : 0 < d) (hs : thickening d I ⊆ Ω) (hc : Coordinate Ω H)
    (hm : ∀ j, MapsTo (φ j) (thickening d I) (thickening d I))
    (hp : ¬ SimultaneouslyProjective I φ) :
    PolynomialExecutions (H '' thickening d I) (fun j => rechart Ω H (φ j)) := by
  apply Or.resolve_left h
  intro hj
  apply hp
  refine ⟨d, hd, H, hc.restrict hs isOpen_thickening, hm, ?_⟩
  intro j
  obtain ⟨a, b, c, e, hdet, he⟩ := hj j
  refine ⟨a, b, c, e, hdet, ?_⟩
  intro z hz
  have hy := he _ (mem_image_of_mem _ hz)
  rw [hc.rechart_at _ (hs hz)] at hy
  exact hy

variable [Finite ι] {p q : ℕ → List ι} {C l r : ℝ} {e : ℕ → ℝ}
open realInterval

theorem FastOn.interval (h : FastOn φ p q (realInterval l r) C e)
    (hlr : l < r) (hφ : ∀ j, IntervalBranch l r (φ j))
    (hfix : ¬ ∃ x : ℝ, x ∈ Icc l r ∧ ∀ j, φ j x = x) (i : ι) :
    SimultaneouslyProjective (realInterval l r) φ ∨
      ∃ s H, IntervalModel (realInterval l r) φ i s H := by
  by_cases hp : SimultaneouslyProjective (realInterval l r) φ
  · exact Or.inl hp
  right
  obtain ⟨s, hs, ht⟩ := common_tubes i hφ hlr
  have hu := ht s hs le_rfl
  obtain ⟨b, a, ρ, hb, ha, ha', hA⟩ := (hφ i).attractor hlr hs (hu i)
  have hconn := ((convex l r).thickening s).isPreconnected
  have hc := hA.coordinate hconn (symmetric l r s) (hu i).real (hu i).injective
    (hu i).noncritical
  have hm (d : ℝ) (hd : 0 < d) (hd' : d ≤ s) (j : ι) := (ht d hd hd' j).maps
  refine ⟨s, koenigs (φ i) b a, hs, hc,
    ⟨b, a, hb, hA.fixed, ha, ha', rfl, hA.coordinate_center, hA.normalized,
      fun _ hz => hA.linearizes hz⟩, hm, ?_⟩
  intro d hd hd'
  have hn : ∃ z ∈ realInterval l r, z ≠ (b : ℂ) := by
    by_cases he : l = b
    · exact ⟨r, ofReal_mem (right_mem_Icc.mpr hlr.le),
        Complex.ofReal_injective.ne (he ▸ hlr.ne')⟩
    exact ⟨l, ofReal_mem (left_mem_Icc.mpr hlr.le), Complex.ofReal_injective.ne he⟩
  have hnone : ¬ ∀ j, φ j b = b := by
    intro he
    obtain ⟨x, hx, hxb⟩ := hb
    exact hfix ⟨b, (Complex.ofReal_injective hxb) ▸ hx, he⟩
  have hsub := (closure_thickening_subset_cthickening d (realInterval l r)).trans
    (cthickening_subset_thickening' hs hd' _)
  have hAlt := h.attractor hA hconn (symmetric l r s) hsub isOpen_thickening
    ((convex l r).thickening d).isPreconnected (compact l r).isBounded.thickening
    (self_subset_thickening hd _) (compact l r) (convex l r).isPreconnected
    (fun _ hz => real hz) hb hn (fun j => (hu j).toBranch) (fun j => (hu j).injective)
    (hm d hd hd'.le) (fun j => (hφ j).maps) ha ha' hnone
  exact hAlt.executions hd (thickening_mono hd'.le _) hc (hm d hd hd'.le) hp

end AnalyticOverlaps.Field
