module

public import PriceHull.Tangent
public import PriceHull.Plane

/-!
# Recovering an auxiliary leg in the original convex hull

The condition here concerns the price of one binary diagonal in a
tangent. Later it follows from the direct-sum scale of the extension.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set Filter Topology MeasureTheory
open scoped Pointwise

variable {X Y E ι : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → X} {K : Set E} {a : E}

def hull (x : ι → E) := convexHull ℝ (range x)

theorem old_mem (x : ι → E) (i : ι) : x i ∈ hull x :=
  subset_convexHull ℝ _ (mem_range_self _)

theorem add_back (x : ι → E) (a : E) {v : E}
    (hv : v ∈ hull (fun i => x i - a)) : a + v ∈ hull x := by
  have h : a + v ∈ a +ᵥ hull (fun i => x i - a) := mem_vadd_set.mpr ⟨v,hv,rfl⟩
  rw [hull, ← convexHull_vadd, vadd_set_range] at h
  simpa only [vadd_eq_add, add_sub_cancel, hull] using h

theorem flat_step (C : CN X) (hf : FlatOn f K) (ha : a ∈ K)
    (hK : Convex ℝ K) {y : E} (hy : y ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.join (f a) (f y) t = f (a + t • (y-a)) := by
  have he : a + t • (y-a) ∈ K := hK.add_smul_sub_mem ha hy ht
  apply C.unique _ _ _ ht
  · rw [hf he ha, hf ha hy, show a + t • (y-a) = bary a y t by unfold bary; module,
      bary_start _ _ ht]
  · rw [hf he hy, hf ha hy, show a + t • (y-a) = bary a y t by unfold bary; module,
      bary_finish _ _ ht]

def direction (C : CN X) {o : X} (T : Tangent o Y) (b : X) :=
  T.point (C.join o b)

theorem old_direction (C : CN X) (T : Tangent (f a) Y) (hf : FlatOn f K)
    (ha : a ∈ interior K) (hK : Convex ℝ K) {y : E} (hy : y ∈ K) :
    direction C T (f y) = tangentBase f a T (y-a) := by
  apply tangent_congr T (controlled_join C _ _) (controlled_linear hf ha _)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact flat_step C hf (interior_subset ha) hK hy (Ioo_subset_Icc_self ht)

theorem recover_aux [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure (Ambient E)} [μ.IsOpenPosMeasure]
    (hint : Integrable (fun g => ‖g‖) μ) {width : (ι → Y) → Y → ℝ}
    (hw : FlatWidths μ width) (C : CN X) (T : Tangent (f a) Y)
    {x : ι → E} (hf : FlatOn f (hull x)) (ha : a ∈ interior (hull x))
    (b : X) (hd : DifferentiableAt ℝ (sqDist f b) a) (i : ι)
    (hcost : width (direction C T ∘ f ∘ x) (direction C T b) ≤
      width (direction C T ∘ f ∘ x) (direction C T (f (x i)))) :
    ∃ z ∈ hull x, direction C T (f z) = direction C T b := by
  let p (j : ι) := x j - a
  have cv : Convex ℝ (hull x) := convex_convexHull ℝ _
  have he : direction C T ∘ f ∘ x = tangentBase f a T ∘ p :=
    funext (fun j => old_direction C T hf ha cv (old_mem x j))
  rw [he, old_direction C T hf ha cv (old_mem x i)] at hcost
  obtain ⟨v,hv,hb⟩ := apex_mem hint hw T.cn (tangent_isometry T hf ha)
    (tangent_cosine C T hf ha b hd) p i hcost
  have hz := add_back x a hv
  exact ⟨a + v,hz,by rw [old_direction C T hf ha cv hz, add_sub_cancel_left]; exact hb⟩

end PhasePrices.Hull
