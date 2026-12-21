import CutOverlaps.AbsoluteEndpoint

noncomputable section

/-! Use the integer duration of each actual word as
its comparison scale. A strictly positive letter clock
makes these scales diverge on every path. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology Finset
namespace CutOverlaps.Dictionary.Natural
open Transfer Lags Phase

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

def L (s : A → RatioMark K) (n : ℕ) (x : Path A) := depth (multiply s n x)

def B (s : A → RatioMark K) (c : A → Space K) := Affine.point (RatioMark.linear s) c

theorem floor (n : ℕ) (x : Path A) :
    L s n x = ⌊time (RatioMark.timeOf s) x n⌋₊ := by
  rw [L,depth,RatioMark.cost_word]

theorem ratio (n : ℕ) (x : Path A) :
    (multiply s n x).ratio ≤ period (L s n x) := by
  let q := multiply s n x
  apply (Ball.order q.pos (period_pos _)).mp
  rw [period,Angles.bits_tolerance]
  exact Nat.floor_le (bits_nonneg q.pos.le q.small)

include r

theorem duration (n : ℕ) (x : Path A) :
    r.lo*n ≤ time (RatioMark.timeOf s) x n ∧ time (RatioMark.timeOf s) x n ≤ r.hi*n := by
  constructor
  · simpa only [sum_const,card_range,nsmul_eq_mul,time,mul_comm] using
      sum_le_sum (s := range n) (fun i _ => r.lower (x i))
  simpa only [sum_const,card_range,nsmul_eq_mul,time,mul_comm] using
    sum_le_sum (s := range n) (fun i _ => r.upper (x i))

theorem level_bound (n : ℕ) (x : Path A) : L s n x ≤ r.horizon n := by
  rw [floor]
  refine (Nat.floor_le_ceil _).trans (Nat.ceil_mono (duration r n x).2)

theorem grows (x : Path A) : Tendsto (fun n => L s n x) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((k:ℝ)/r.lo))] with n hn
  rw [floor]
  apply Nat.le_floor
  exact ((div_le_iff₀ r.positive).mp hn).trans
    (le_trans (mul_comm _ _).le (duration r n x).1)

theorem shrinks (x : Path A) :
    Tendsto (fun n => period (L s n x)) atTop (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_iff.mpr ⟨Ball.periods_zero.comp (grows r x),
    Eventually.of_forall fun _ => period_pos _⟩

end CutOverlaps.Dictionary.Natural

/-! The canonical image point is the genuine limit
of translations of the origin under the affine
prefixes. It is measurable in the original path. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Dictionary.Natural
open Transfer Phase

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

include norm in
theorem fits (x : Path A) {n j : ℕ} (h : n ≤ j) :
    dist (B s c j x) (B s c n x) ≤ (multiply s n x).ratio := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  let z := B s c m (shift n x)
  let a := multiply s n x
  have b : ‖a.act z‖ = a.ratio * ‖z‖ := by
    simpa only [map_zero,dist_zero_right] using a.metric z 0
  have e : B s c (n+m) x = B s c n x + a.act z := by
    unfold a z B
    rw [Affine.split,RatioMark.act_word]
  rw [e,dist_eq_norm,add_sub_cancel_left,b]
  exact mul_le_of_le_one_right a.pos.le (Layout.unit s c norm m _)

include r norm in
theorem converges (x : Path A) :
    ∃ y : Space K, Tendsto (fun n => B s c n x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε pos
  obtain ⟨n,small⟩ := ((Ball.periods_zero.comp (grows r x)).eventually_lt_const pos).exists
  exact ⟨n,fun j hj => ((fits norm x hj).trans (ratio _ _)).trans_lt small⟩

def code (x : Path A) := (converges r norm x).choose

theorem tends (x : Path A) :
    Tendsto (fun n => B s c n x) atTop (𝓝 (code r norm x)) :=
  (converges r norm x).choose_spec

theorem error (x : Path A) (n : ℕ) :
    dist (code r norm x) (B s c n x) ≤ period (L s n x) := by
  refine le_of_tendsto ((tends r norm x).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop n] with j h
  exact (fits norm x h).trans (ratio _ _)

theorem same_translation {n : ℕ} {x y : Path A} (h : block 0 n x = block 0 n y) :
    B s c n x = B s c n y :=
  congrFun (multiply_depends (Affine.letter (RatioMark.linear s) c) n h) 0

theorem measurable [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] : Measurable (code r norm) := by
  apply measurable_of_tendsto_metrizable (f := B s c)
  · intro n
    have eq : B s c n = (fun w : Word A n => B s c n (extend w)) ∘ block 0 n := by
      funext x
      exact (same_translation (read_extend (block 0 n x))).symm
    rw [eq]
    exact (measurable_of_countable _).comp (measurable_block _ _)
  exact tendsto_pi_nhds.mpr fun x => tends r norm x

end CutOverlaps.Dictionary.Natural
