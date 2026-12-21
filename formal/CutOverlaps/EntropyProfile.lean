import CutOverlaps.FastPrefixes
import CutOverlaps.ProfileArithmetic

/-! The uniform entropy profile of the actual coding follows
from the cut assumption, the one-letter analytic estimates,
and the ratio of projection entropy to Lyapunov exponent. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Phase.Presentation
open Components Angles Observation

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem on_core : Measurable s.point := (coded_measurable s).subtype_mk

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] [CompactSpace I] in
theorem injective_inner (r : RegularSystem g I J) (a : A) : Function.Injective (r.inner a).map :=
  fun _ _ h => Subtype.ext (r.injective a (r.sub (Subtype.property _))
    (r.sub (Subtype.property _)) (congrArg Subtype.val h))

def projectionEntropy (p : Process A) := (s.observed s.on_core).projection p

def ratio (p : Process A) := s.projectionEntropy p / s.lyapunov p

theorem projection_bounds (p : Process A) :
    0 ≤ s.projectionEntropy p ∧ s.projectionEntropy p ≤ rateOf r.inner p :=
  ⟨s.projection_nonneg s.on_core (injective_inner r) p,
    s.projection_rate s.on_core (injective_inner r) p⟩

variable [Fintype K]

theorem entropy_profile (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)
    (p : Process A) : UniformProfile p s.coding (s.ratio p) := by
  intro t gt
  have pos := s.lyapunov_positive d live sub p
  obtain ⟨a,ε,ha,below,small,pay⟩ := ProfileArithmetic.choose_loss pos
    (show s.projectionEntropy p / s.lyapunov p < t from gt) (Fintype.card K)
  obtain ⟨B,mB,price,C,all⟩ := s.simultaneous_prefixes d live sub p below small
  have limit := s.info_limit s.on_core (injective_inner r) p
  have bound := limit.eventually (gt_mem_nhds
    (show s.projectionEntropy p < s.projectionEntropy p + ε from lt_add_of_pos_right _ small))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (bound.and (eventually_gt_atTop 0))
  have nn := add_nonneg (s.projection_bounds p).1 small.le
  filter_upwards [ProfileArithmetic.choose_prefix ha nn pay C (listCost K) N] with L levels
  intro u
  obtain ⟨n,hn,ready,high⟩ := levels
  obtain ⟨entry,live⟩ := hN n hn
  have q : (s.observed s.on_core).pointInfo p n ≤ (s.projectionEntropy p+ε)*n :=
    ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp entry).le
  exact (s.profile_cost p s.on_core mB (all n L ready) u).trans
    ((add_le_add q (add_le_add le_rfl (mul_le_mul_of_nonneg_right price
      (by positivity)))).trans high)

end CutOverlaps.Phase.Presentation
