module

public import PriceHull.Width
public import PriceHull.Region
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# A width-saturated auxiliary direction belongs to the old hull

The sole price input in this module is the convex-region diagonal law.
A label on the old list together with one extra point cannot keep its old
price if the extra point has a component outside the old convex hull.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open RealInnerProductSpace Set MeasureTheory

variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace Y] [Fintype ι] [Nonempty ι]

abbrev Ambient (E : Type*) := WithLp 2 (E × ℝ)

def ground : E →ₗᵢ[ℝ] Ambient E where
  toFun v := WithLp.toLp 2 (v,0)
  map_add' a b := by rw [← WithLp.toLp_add]; simp
  map_smul' c a := by rw [← WithLp.toLp_smul]; simp
  norm_map' v := WithLp.norm_toLp_fst 2 E ℝ v

theorem apex_model {u : Y} {base : E → Y} {w : E} {h : ℝ}
    (he : ∀ v, dist u (base v) ^ 2 = ‖v-w‖^2 + h^2) (v : E) :
    dist u (base v) = dist (WithLp.toLp 2 (w,h)) (ground v) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [he, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  change ‖v-w‖^2 + h^2 = ‖w-v‖^2 + ‖h-0‖^2
  rw [norm_sub_rev, sub_zero, Real.norm_eq_abs, sq_abs]

theorem support_repeat (p : ι → E) (i : ι) :
    supportValue (adjoin p (p i)) = supportValue p := by
  funext g
  refine le_antisymm (Finset.sup'_le _ _ ?_) (support_adjoin_le _ _ _)
  rintro (_ | j) _
  · exact Finset.le_sup' (fun k => ⟪g,p k⟫) (Finset.mem_univ i)
  · exact Finset.le_sup' (fun k => ⟪g,p k⟫) (Finset.mem_univ j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The measure includes the positive scalar in the normalization of width.
This is the convex-region diagonal law, ATG Theorem 4.2, used externally. -/
def FlatWidths (μ : Measure (Ambient E)) (width : (ι → Y) → Y → ℝ) : Prop :=
  ∀ (R : Set (Ambient E)), Convex ℝ R → ∀ f : Ambient E → Y, FlatOn f R →
    ∀ (p : ι → Ambient E) (z : Ambient E), (∀ i, p i ∈ R) → z ∈ R →
      width (f ∘ p) (f z) = ∫ g, supportValue (adjoin p z) g ∂μ

theorem apex_mem {μ : Measure (Ambient E)} [μ.IsOpenPosMeasure]
    (hint : Integrable (fun g => ‖g‖) μ)
    {width : (ι → Y) → Y → ℝ} (hw : FlatWidths μ width) (C : CN Y)
    {u : Y} {base : E → Y} (hb : Isometry base)
    (he : ∃ (w : E) (h : ℝ), ∀ v, dist u (base v) ^ 2 = ‖v-w‖^2 + h^2)
    (p : ι → E) (i : ι) (hcost : width (base ∘ p) u ≤ width (base ∘ p) (base (p i))) :
    ∃ v ∈ convexHull ℝ (range p), base v = u := by
  obtain ⟨w,h,he⟩ := he
  let D : ConeData E (Ambient E) Y :=
    ⟨C,base,hb,u,ground,WithLp.toLp 2 (w,h),apex_model he⟩
  obtain ⟨f,hf,hp,ht⟩ := flat_region D
  let x := D.plane ∘ p
  have hx (i : ι) : x i ∈ coneRegion D := base_mem_region D (p i)
  have eq : f ∘ x = base ∘ p := funext (fun i => hp (p i))
  have h₁ := hw _ (convex_convexHull ℝ _) f hf x D.top hx (top_mem_region D)
  have h₂ := hw _ (convex_convexHull ℝ _) f hf x (x i) hx (hx i)
  rw [eq, ht] at h₁
  rw [eq, show f (x i) = base (p i) from hp _, support_repeat] at h₂
  have hm : D.top ∈ convexHull ℝ (range x) := by
    by_contra hnot
    have hlt := strict_width x hnot hint
    rw [← h₂, ← h₁] at hlt
    exact hlt.not_ge hcost
  have hlin : IsLinearMap ℝ D.plane := D.plane.toLinearMap.isLinear
  rw [show range x = D.plane '' range p from range_comp _ _,
    ← hlin.image_convexHull] at hm
  obtain ⟨v,hv,heq⟩ := hm
  exact ⟨v,hv,(hp v).symm.trans ((congrArg f heq).trans ht)⟩

end PhasePrices.Hull
