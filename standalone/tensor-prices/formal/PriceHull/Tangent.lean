module

public import PriceHull.Squeeze

/-!
# Metric interface to pointed ultralimits

A tangent uses a single filter refining the positive germ. Its only
limit assumption is convergence of rescaled distances on representative
curves. In particular, isometry of the old flat, the cosine identity and
the behavior of each old ray are conclusions, not part of the interface.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open Filter Topology Set

variable {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Controlled (o : X) (p : ℝ → X) : Prop :=
  ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (p t) o ≤ c * t

/-- The metric part of the external pointed ultralimit theorem. The
representative map need only be specified on controlled curves. -/
structure Tangent (o : X) (Y : Type*) [MetricSpace Y] where
  cn : CN Y
  along : Filter ℝ
  proper : along.NeBot
  near : along ≤ 𝓝[>] (0 : ℝ)
  point : (ℝ → X) → Y
  distance : ∀ p q, Controlled o p → Controlled o q →
    Tendsto (fun t => dist (p t) (q t) / t) along (𝓝 (dist (point p) (point q)))

theorem controlled_join (C : CN X) (x b : X) : Controlled x (C.join x b) := by
  refine ⟨dist x b, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact (C.start _ _ (Ioo_subset_Icc_self ht)).le.trans_eq (mul_comm _ _)

theorem tangent_congr {o : X} (T : Tangent o Y) {p q : ℝ → X}
    (hp : Controlled o p) (hq : Controlled o q) (he : p =ᶠ[𝓝[>] (0 : ℝ)] q) :
    T.point p = T.point q := by
  have : T.along.NeBot := T.proper
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique (T.distance _ _ hp hq) (tendsto_const_nhds.congr' ?_)
  filter_upwards [he.filter_mono T.near] with t ht
  simp [ht]

def linearPath (f : E → X) (a v : E) (t : ℝ) := f (a + t • v)

variable {f : E → X} {K : Set E} {a : E}

theorem controlled_linear (hf : FlatOn f K) (ha : a ∈ interior K) (v : E) :
    Controlled (f a) (linearPath f a v) := by
  refine ⟨‖v‖, ?_⟩
  filter_upwards [towards_mem ha v, self_mem_nhdsWithin] with t hv ht
  rw [linearPath, hf hv (interior_subset ha), dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (show 0 < t from ht), mul_comm]

def tangentBase (f : E → X) (a : E) (T : Tangent (f a) Y) (v : E) :=
  T.point (linearPath f a v)

theorem tangent_isometry (T : Tangent (f a) Y)
    (hf : FlatOn f K) (ha : a ∈ interior K) : Isometry (tangentBase f a T) := by
  have : T.along.NeBot := T.proper
  intro v w
  rw [edist_dist, edist_dist]
  congr 1
  refine tendsto_nhds_unique (T.distance _ _ (controlled_linear hf ha v)
    (controlled_linear hf ha w)) (tendsto_const_nhds.congr' ?_)
  apply Filter.Eventually.filter_mono T.near
  filter_upwards [towards_mem ha v, towards_mem ha w,
    Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t hv hw ht
  change dist v w = dist (linearPath f a v t) (linearPath f a w t) / t
  rw [linearPath, linearPath, hf hv hw, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_div_cancel_left₀ _ ht.1.ne']

theorem tangent_cosine [FiniteDimensional ℝ E] (C : CN X) (T : Tangent (f a) Y)
    (hf : FlatOn f K) (ha : a ∈ interior K) (b : X)
    (hd : DifferentiableAt ℝ (sqDist f b) a) :
    ∃ (w : E) (h : ℝ), ∀ v,
      dist (T.point (C.join (f a) b)) (tangentBase f a T v) ^ 2 = ‖v-w‖^2 + h^2 := by
  have : T.along.NeBot := T.proper
  apply tangent_distances C b T.near hf ha hd
  intro v
  have h := (T.distance _ _ (controlled_join C (f a) b) (controlled_linear hf ha v)).pow 2
  unfold rescaledSq
  simpa only [linearPath, tangentBase, div_pow] using h

end PhasePrices.Hull
