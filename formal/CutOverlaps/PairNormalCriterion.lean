import CutOverlaps.PairNormalDictionary
import CutOverlaps.PairNormalLimit
import CutOverlaps.PairSliceOrdinary

/-! The normal-space obstruction. The ambient formula is equivalent
to its restricted version plus a conditional rotation rate at the
least minimizing T, while all projections require the unconditional rate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A}


def relativeSmall (l : invariant s L) (into : ∀ i, c i ∈ L) (p : Process A) (T : Plane K) :=
  Tendsto (fun n : ℕ => entropy p.law univ (productLabel (normalRotation l) n)
    (productLabel (restricted l into T) n) / n) atTop (𝓝 0)

def normalSmall (l : invariant s L) (p : Process A) :=
  Tendsto (fun n : ℕ => entropyOf p (productLabel (normalRotation l) n) / n) atTop (𝓝 0)

def firstRestricted (l : invariant s L) (into : ∀ i, c i ∈ L) (p : Process A) (T : Plane K) :=
  let cost := fun V : Plane K => (finrank ℝ V : ℝ) + rateOf (restricted l into V) p / Natural.chi p s
  T ≤ L ∧ invariant s T ∧
    (∀ V, V ≤ L → invariant s V → cost T ≤ cost V) ∧
    (∀ V, V ≤ L → invariant s V → cost T = cost V → T ≤ V)

theorem First.actual (f : First s c p L T) (l : invariant s L) (into : ∀ i, c i ∈ L) :
    firstRestricted l into p T := by
  refine ⟨f.contained,f.stable,?_,?_⟩
  · intro V sub v
    dsimp only
    rw [restricted_rate p l into f.stable f.contained,restricted_rate p l into v sub]
    exact f.minimal V sub v
  intro V sub v eq
  dsimp only at eq
  rw [restricted_rate p l into f.stable f.contained,restricted_rate p l into v sub] at eq
  exact f.least V sub v eq

theorem relative_iff (l : invariant s L) (into : ∀ i, c i ∈ L)
    (t : invariant s T) (sub : T ≤ L) :
    relativeSmall l into p T ↔ rateOf (induced s c T) p = rateOf (induced s c (T ⊔ Lᗮ)) p := by
  have lim := normal_limit p l into t sub
  unfold relativeSmall
  simp only [restricted_labels l into t sub]
  constructor
  · exact fun h => sub_eq_zero.mp (tendsto_nhds_unique lim h)
  intro eq
  rwa [eq,sub_self] at lim

theorem normal_iff (l : invariant s L) (into : ∀ i, c i ∈ L) :
    normalSmall l p ↔ rateOf (induced s c L) p = 0 := by
  rw [normal_rate p l into]
  have lim := rate_limit (normalRotation l) p
  exact ⟨fun h => tendsto_nhds_unique lim h,fun e => by rwa [e] at lim⟩

theorem Report.normal_criterion (h : Report s c p) (l : invariant s L)
    (into : ∀ i, c i ∈ L) :
    (∃ T, firstRestricted l into p T ∧
      (IsLeast (scores s c p ⊥) (projected s c p ⊥) ↔
        (finrank ℝ T : ℝ) + rateOf (restricted l into T) p / Natural.chi p s =
          projected s c p ⊥ ∧ relativeSmall l into p T)) ∧
    (ordinary s c p ↔ onSpan l into p ∧ normalSmall l p) := by
  obtain ⟨T,f⟩ := first (c := c) l h.positive
  refine ⟨⟨T,f.actual l into,?_⟩,?_⟩
  · rw [h.ambient_iff l into f,relative_iff l into f.stable f.contained,
      restricted_rate p l into f.stable f.contained,restrictedScore]
  rw [h.ordinary_iff_reduced l into,h.onSpan_iff l into,normal_iff l into]

theorem Report.under_span (h : Report s c p) (l : invariant s L)
    (into : ∀ i, c i ∈ L) (small : onSpan l into p) :
    (∃ T, firstRestricted l into p T ∧
      (IsLeast (scores s c p ⊥) (projected s c p ⊥) ↔ relativeSmall l into p T)) ∧
    (ordinary s c p ↔ normalSmall l p) := by
  obtain ⟨T,f⟩ := first (c := c) l h.positive
  refine ⟨⟨T,f.actual l into,?_⟩,?_⟩
  · rw [h.ambient_iff l into f,f.hit l into small,eq_self_iff_true,true_and,
      relative_iff l into f.stable f.contained]
  rw [(h.normal_criterion l into).2,and_iff_right small]


end CutOverlaps.Dictionary.MetricCode
