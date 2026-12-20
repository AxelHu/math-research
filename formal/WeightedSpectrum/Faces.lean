import WeightedSpectrum.Envelope
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Semicontinuity.Basic

/-! The zero-cost face and the exposed maxima of normalized rates.
The two coordinates divide by the same positive mean length.
This changes the weights in convex combinations. -/

noncomputable section
namespace WeightedSpectrum

open Set Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A scalar statistic with positive, possibly changed, mixture weights. -/
def Mixes (K : Set E) (u : E → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ openSegment ℝ x y,
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ u z = a * u x + b * u y

section
variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem extreme_max {K : Set E} {u : E → ℝ}
    (hk : IsCompact K) (hn : K.Nonempty) (hu : UpperSemicontinuousOn u K)
    (hm : Mixes K u) : ∃ x ∈ K.extremePoints ℝ, IsMaxOn u K x := by
  obtain ⟨p, hp, top⟩ := hu.exists_isMaxOn hn hk
  let S := K ∩ u ⁻¹' Ici (u p)
  have hs : IsCompact S := hu.isCompact_inter_preimage_Ici hk _
  have he : IsExtreme ℝ K S := by
    refine ⟨inter_subset_left, ?_⟩
    intro x hx y hy z hz hseg
    obtain ⟨a, b, ha, hb, hab, hz'⟩ := hm x hx y hy z hseg
    refine ⟨hx, ?_⟩
    change u p ≤ u x
    have h₀ : u p ≤ u z := hz.2
    have hy' : u y ≤ u p := top hy
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left hy' hb.le,
      congrArg (fun t : ℝ => t * u p) hab, hz', h₀]
  obtain ⟨x, hx⟩ := hs.extremePoints_nonempty ⟨p, hp, show u p ≤ u p from le_rfl⟩
  have hx' : x ∈ S := hx.1
  refine ⟨x, he.extremePoints_subset_extremePoints hx, isMaxOn_iff.mpr ?_⟩
  exact fun _ hy => (top hy).trans (show u p ≤ u x from hx'.2)

end

/-- Raw intercept and price per unit of length. No upper bound of one
is imposed on the intercept. -/
structure Rates (K : Set E) where
  d : E → ℝ
  z : E → ℝ
  compact : IsCompact K
  upper : UpperSemicontinuousOn d K
  lower : LowerSemicontinuousOn z K
  nonneg : ∀ x ∈ K, 0 ≤ z x
  zero : ∃ x ∈ K, z x = 0
  mix : ∀ x ∈ K, ∀ y ∈ K, ∀ w ∈ openSegment ℝ x y,
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      d w = a * d x + b * d y ∧ z w = a * z x + b * z y

namespace Rates

variable {K : Set E} (p : Rates K)

def zeroFace := K ∩ p.z ⁻¹' Iic 0

def raw (c : ℝ) (x : E) : ℝ := p.d x - c * p.z x

def capped (c : ℝ) (x : E) : ℝ := min 1 (p.d x) - c * p.z x

include p in
theorem ne : K.Nonempty := by
  obtain ⟨x, hx, _⟩ := p.zero
  exact ⟨x, hx⟩

theorem zero_mem {x : E} : x ∈ p.zeroFace ↔ x ∈ K ∧ p.z x = 0 := by
  exact ⟨fun h => ⟨h.1, le_antisymm h.2 (p.nonneg x h.1)⟩, fun h => ⟨h.1, h.2.le⟩⟩

theorem zero_extreme : IsExtreme ℝ K p.zeroFace := by
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy w hw hseg
  obtain ⟨a, b, ha, hb, _, _, hz⟩ := p.mix x hx y hy w hseg
  have hw' : p.z w ≤ 0 := hw.2
  refine ⟨hx, show p.z x ≤ 0 from ?_⟩
  by_contra! h
  linarith only [hw', hz, mul_pos ha h, mul_nonneg hb.le (p.nonneg y hy)]

theorem raw_upper {c : ℝ} (hc : 0 < c) : UpperSemicontinuousOn (p.raw c) K := by
  have h : UpperSemicontinuousOn (fun x => -(c * p.z x)) K := by
    intro x hx b hb
    have lt : -b / c < p.z x := (div_lt_iff₀ hc).mpr (by linarith)
    filter_upwards [p.lower x hx _ lt] with y hy
    change -(c * p.z y) < b
    linarith [(div_lt_iff₀ hc).mp hy]
  simpa only [raw, sub_eq_add_neg] using p.upper.add h

variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem best_zero : ∃ x ∈ K.extremePoints ℝ, p.z x = 0 ∧ IsMaxOn p.d p.zeroFace x := by
  have hn : p.zeroFace.Nonempty := by
    obtain ⟨x, hx, hz⟩ := p.zero
    exact ⟨x, hx, hz.le⟩
  have hk : IsCompact p.zeroFace := p.lower.isCompact_inter_preimage_Iic p.compact 0
  have hm : Mixes p.zeroFace p.d := by
    intro x hx y hy w hseg
    obtain ⟨a, b, ha, hb, hab, hd, _⟩ := p.mix x hx.1 y hy.1 w hseg
    exact ⟨a, b, ha, hb, hab, hd⟩
  obtain ⟨x, hx, hmax⟩ := extreme_max hk hn (p.upper.mono inter_subset_left) hm
  exact ⟨x, p.zero_extreme.extremePoints_subset_extremePoints hx,
    (p.zero_mem.mp hx.1).2, hmax⟩

theorem best_raw {c : ℝ} (hc : 0 < c) :
    ∃ x ∈ K.extremePoints ℝ, IsMaxOn (p.raw c) K x := by
  apply extreme_max p.compact p.ne (p.raw_upper hc)
  intro x hx y hy w hseg
  obtain ⟨a, b, ha, hb, hab, hd, hz⟩ := p.mix x hx y hy w hseg
  refine ⟨a, b, ha, hb, hab, ?_⟩
  unfold raw
  rw [hd, hz]
  ring

end Rates
end WeightedSpectrum
