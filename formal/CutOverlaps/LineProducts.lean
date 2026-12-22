import CutOverlaps.LineChart
import CutOverlaps.AbsoluteEquality

/-!
The coded similarity point is the image of the original coded point.
Every equality of affine products pulls back to equality on the whole
interval. This direction already gives the upper bound on the rate.
The sign products are determined by letter counts.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Frame
open Components Dictionary Dictionary.Transfer

variable {A : Type*} {f : A → ℝ → ℝ} (q : Frame f)
    (inv : ∀ a, MapsTo (f a) segment segment)

theorem injective : InjOn q.h segment := by
  intro x hx y hy e
  have h := q.lower hx hy
  rw [e,dist_self,mul_zero] at h
  exact dist_le_zero.mp h

include inv in
theorem product (n : ℕ) (w : Path A) {x : ℝ} (hx : x ∈ segment) :
    multiply q.letter n w (embed (q.h x)) = embed (q.h (composeMaps f n w x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change multiply q.letter n w (q.letter (w n) (embed (q.h x))) = _
    rw [q.step _ hx,ih (inv _ hx)]
    rfl

include inv in
theorem distance (n : ℕ) (w : Path A) {x y : ℝ} (hx : x ∈ segment) (hy : y ∈ segment) :
    dist (q.h (composeMaps f n w x)) (q.h (composeMaps f n w y)) =
    (multiply q.marker n w).ratio * dist (q.h x) (q.h y) := by
  rw [←metric,←q.product inv n w hx,←q.product inv n w hy,←metric (q.h x) (q.h y)]
  unfold letter
  rw [Affine.action,Affine.action,dist_add_left,←RatioMark.act_word]
  exact (multiply q.marker n w).metric _ _

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (r : Realized f segment Unit) (p : Process A)

def clock := ClockRange.make q.marker q.contract

include inv in
omit [MeasurableSingletonClass A] in
theorem coded (w : Path A) :
    Natural.code q.clock q.bounded w = embed (q.h (r.observation.point w)) := by
  have e : embed (q.h 0) = 0 := by
    ext i
    cases i
    simp [embed,q.centered]
  refine tendsto_nhds_unique (Natural.tends q.clock q.bounded w) ?_
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [Metric.tendsto_nhds.mp (prefix_limit r 0 origin w) (ε / q.C)
    (div_pos pos q.pos)] with n hn
  change dist (multiply q.letter n w 0) _ < _
  rw [←e,q.product inv n w origin,metric]
  exact (q.upper (compose_invariant inv _ _ origin) (r.coded w)).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ q.pos).mp hn))

include inv in
theorem rate_bound : rateOf r.system.inner p ≤ rateOf q.letter p := by
  apply Similarity.comparison
  intro n u v h
  have e := (product_eq _ _ _ _).mp h.1
  apply (product_eq _ _ _ _).mpr
  rw [r.same]
  intro x hx
  apply q.injective (compose_invariant inv n v hx) (compose_invariant inv n u hx)
  have a := congrFun e (embed (q.h x))
  rw [q.product inv n v hx,q.product inv n u hx] at a
  exact (coordinate _).symm.trans ((congrArg (fun z : Space Unit => z ()) a).trans
    (coordinate _))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem signs (n : ℕ) (w : Path A) (x : Space Unit) :
    multiply q.orthogonal n w x = (∏ i ∈ Finset.range n, q.sign (w i)) • x := by
  induction n generalizing x with
  | zero => rw [Finset.range_zero,Finset.prod_empty,one_smul]; rfl
  | succ n ih =>
    change multiply q.orthogonal n w (q.sign (w n) • x) = _
    rw [ih,smul_smul,Finset.prod_range_succ]

theorem sign_rate : rateOf q.orthogonal p = 0 := by
  refine le_antisymm ?_ (ge_of_tendsto (rate_limit q.orthogonal p)
    (Eventually.of_forall fun _ => div_nonneg
      (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)))
  refine le_of_tendsto_of_tendsto (rate_limit q.orthogonal p)
    (Similarity.negligible (Fintype.card A)) (Eventually.of_forall ?_)
  intro n
  have h : (Similarity.counts A n).refines (productLabel q.orthogonal n) := by
    intro x y hy
    rw [Similarity.counts_at] at hy
    change Similarity.tally n y = Similarity.tally n x at hy
    apply (product_eq _ _ _ _).mpr
    apply LinearMap.ext
    intro z
    rw [q.signs,q.signs,Similarity.scalars q.sign n y,Similarity.scalars q.sign n x,hy]
  have claim : entropyOf p (productLabel q.orthogonal n) ≤ entropyOf p (Similarity.counts A n) := by
    let E := Similarity.counts A n
    let F := productLabel q.orthogonal n
    have same : E.pair F = E := Cells.ext fun x => inter_eq_left.mpr (h x)
    have gone : Cells.entropy p.law univ F E = 0 := by
      simp only [Cells.entropy,Cells.score,same,sub_self,integral_zero]
    have nonneg := Cells.entropy_nonneg p.law MeasurableSet.univ E F
    have rule := swap_cost p F E
    change entropyOf p F ≤ entropyOf p E
    linarith only [gone,nonneg,rule]
  exact div_le_div_of_nonneg_right (claim.trans (Similarity.price p n)) (Nat.cast_nonneg n)

end CutOverlaps.Line.Frame
