module

public import PriceHull.Recover

/-!
# Homogeneity and interpolation of prices

A test is a fixed nonzero tensor. The hypotheses used here are scalar
identities and inequalities on placements. In particular, neither a
minimizer nor a choice of replacement points is included in these data.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set Filter Topology

abbrev Prices (U S X : Type*) := U → (S → X) → ℝ

variable {U S X Y E : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Homogeneous (H : Prices U S E) : Prop where
  translate : ∀ A p a, H A (fun i => a + p i) = H A p
  scale : ∀ A p (t : ℝ), 0 < t → H A (fun i => t • p i) = t * H A p

structure ConvexPrices (C : CN X) (P : Prices U S X) : Prop where
  collapse : ∀ A x, P A (fun _ => x) = 0
  joint : ∀ A p q (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    P A (fun i => C.join (p i) (q i) t) ≤ (1-t) * P A p + t * P A q

/-- Value compatibility in the external ultralimit. -/
def PriceLimit {o : X} (T : Tangent o Y) (P : Prices U S X) (P₀ : Prices U S Y) : Prop :=
  ∀ (A : U) (p : S → ℝ → X), (∀ i, Controlled o (p i)) →
    Tendsto (fun t => P A (fun i => p i t) / t) T.along
      (𝓝 (P₀ A (fun i => T.point (p i))))

variable {P : Prices U S X} {P₀ : Prices U S Y} {H : Prices U S E}
  {C : CN X} {f : E → X} {a : E} {K : Set E}

theorem homothety (h : Homogeneous H) (A : U) (p : S → E) (a : E)
    {t : ℝ} (ht : 0 < t) :
    H A (fun i => a + t • (p i - a)) = t * H A p := by
  rw [h.translate A (fun i => t • (p i - a)), h.scale A (fun i => p i - a) t ht]
  congr 1
  simpa only [add_sub_cancel] using (h.translate A (fun i => p i - a) a).symm

theorem tangent_price_le {o : X} {T : Tangent o Y} (hc : ConvexPrices C P)
    (hl : PriceLimit T P P₀) (A : U) (p : S → X) :
    P₀ A (direction C T ∘ p) ≤ P A p := by
  have : T.along.NeBot := T.proper
  apply le_of_tendsto (hl A (fun i => C.join o (p i)) (fun _ => controlled_join C _ _))
  apply Filter.Eventually.filter_mono T.near
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hh := hc.joint A (fun _ => o) p t (Ioo_subset_Icc_self ht)
  rw [hc.collapse, mul_zero, zero_add, mul_comm] at hh
  exact (div_le_iff₀ ht.1).mpr hh

/-- Agreement on the old Euclidean hull persists exactly in the tangent. -/
theorem tangent_price_eq {T : Tangent (f a) Y}
    (hH : Homogeneous H) (hc : CN X) (hl : PriceLimit T P P₀)
    (hf : FlatOn f K) (hK : Convex ℝ K) (ha : a ∈ K)
    (hag : ∀ A p, (∀ i, p i ∈ K) → P A (f ∘ p) = H A p)
    (A : U) (p : S → E) (hp : ∀ i, p i ∈ K) :
    P₀ A (direction hc T ∘ (f ∘ p)) = H A p := by
  have : T.along.NeBot := T.proper
  refine tendsto_nhds_unique
    (hl A (fun i => hc.join (f a) (f (p i))) (fun _ => controlled_join hc _ _))
    (tendsto_const_nhds.congr' ?_)
  apply Filter.Eventually.filter_mono T.near
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  let q (i : S) := a + t • (p i - a)
  have he : (fun i => hc.join (f a) (f (p i)) t) = f ∘ q :=
    funext fun i => flat_step hc hf ha hK (hp i) (Ioo_subset_Icc_self ht)
  have hq (i : S) : q i ∈ K := hK.add_smul_sub_mem ha (hp i) (Ioo_subset_Icc_self ht)
  change H A p = P A (fun i => hc.join (f a) (f (p i)) t) / t
  rw [he, hag A q hq, show H A q = t * H A p from homothety hH A p a ht.1,
    mul_div_cancel_left₀ _ ht.1.ne']

end PhasePrices.Hull
