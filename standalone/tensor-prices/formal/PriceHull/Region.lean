module

public import PriceHull.Cone
public import Mathlib.Analysis.Convex.Join

/-!
# Realization on the whole Euclidean convex hull

The interpolated points in the target assemble into a genuine isometric
embedding of a convex set. This is the hypothesis needed by the external
convex-region diagonal law.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open Set

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X]

/-- A distance-preserving map on a subset, with arbitrary values elsewhere. -/
def FlatOn (f : E → X) (K : Set E) : Prop :=
  ∀ ⦃a⦄, a ∈ K → ∀ ⦃b⦄, b ∈ K → dist (f a) (f b) = dist a b

variable (D : ConeData E F X)

def coneRegion : Set F := convexHull ℝ (insert D.top (range D.plane))

theorem base_mem_region (v : E) : D.plane v ∈ coneRegion D :=
  subset_convexHull ℝ _ (Or.inr (mem_range_self v))

theorem top_mem_region : D.top ∈ coneRegion D :=
  subset_convexHull ℝ _ (mem_insert _ _)

theorem region_rays {x : F} (hx : x ∈ coneRegion D) :
    ∃ a : E, ∃ s ∈ Icc (0 : ℝ) 1, model D a s = x := by
  have cv : Convex ℝ (range D.plane) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ r s _ _ _
    exact ⟨r • a + s • b, by rw [map_add, map_smul, map_smul]⟩
  rw [coneRegion, convexHull_insert (range_nonempty _), cv.convexHull_eq, mem_convexJoin] at hx
  obtain ⟨_, rfl : _ = D.top, _, ⟨v,rfl⟩, s,t,hs,ht,he,hx⟩ := hx
  refine ⟨v, s, ⟨hs, by linarith⟩, ?_⟩
  rw [model, bary, show 1 - s = t by linarith, add_comm, hx]

theorem flat_region :
    ∃ f : F → X, FlatOn f (coneRegion D) ∧
      (∀ a, f (D.plane a) = D.base a) ∧ f D.top = D.apex := by
  classical
  have h : ∀ x : F, ∃ y : X, ∀ a s, s ∈ Icc (0 : ℝ) 1 → model D a s = x → ray D a s = y := by
    intro x
    by_cases hx : x ∈ coneRegion D
    · obtain ⟨v,t,ht,he⟩ := region_rays D hx
      refine ⟨ray D v t, ?_⟩
      intro a s hs ha
      exact dist_eq_zero.mp (by rw [ray_pair D _ _ hs ht, ha, he, dist_self])
    · refine ⟨D.apex, ?_⟩
      intro a s hs ha
      exfalso
      apply hx
      rw [← ha]
      exact (convex_convexHull ℝ _) (base_mem_region D a) (top_mem_region D)
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
  choose f hf using h
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨v,t,ht,hxt⟩ := region_rays D hx
    obtain ⟨w,s,hs,hys⟩ := region_rays D hy
    rw [← hf x v t ht hxt, ← hf y w s hs hys, ray_pair D _ _ ht hs, hxt, hys]
  · intro a
    rw [← hf _ a 0 (left_mem_Icc.mpr zero_le_one) (by simp [model, bary]), ray, D.cn.zero]
  · rw [← hf _ 0 1 (right_mem_Icc.mpr zero_le_one) (by simp [model, bary]), ray, D.cn.one]

end PhasePrices.Hull
