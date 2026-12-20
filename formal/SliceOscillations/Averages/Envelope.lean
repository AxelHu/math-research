import SliceOscillations.Averages.Forward

/-! A finite running maximum of the centered partial sums. On the set
where the maximum is positive it is attained at a positive index. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Envelope

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open Forward

variable {X : Type*} {r : ℕ → X → ℝ} {t : ℝ}

def peak (r : ℕ → X → ℝ) (t : ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | k+1, x => max (peak r t k x) (partialSum r t (k+1) x)

def event (r : ℕ → X → ℝ) (t : ℝ) (N : ℕ) := {x | 0 < peak r t N x}

theorem growing (r : ℕ → X → ℝ) (t : ℝ) (x : X) : Monotone (fun n => peak r t n x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem nonneg (r : ℕ → X → ℝ) (t : ℝ) (n : ℕ) (x : X) : 0 ≤ peak r t n x :=
  growing r t x (Nat.zero_le _)

theorem contains {k N : ℕ} (a : k ≤ N) (x : X) : partialSum r t k x ≤ peak r t N x := by
  refine le_trans ?_ (growing r t x a)
  cases k with
  | zero => simp [partialSum,peak]
  | succ => exact le_max_right _ _

theorem attain {N : ℕ} {x : X} (e : x ∈ event r t N) :
    ∃ k < N, peak r t N x = partialSum r t (k+1) x := by
  change 0 < peak r t N x at e
  induction N with
  | zero => simp [peak] at e
  | succ n ih =>
    rw [peak] at e ⊢
    rcases le_total (peak r t n x) (partialSum r t (n+1) x) with h|h
    · exact ⟨n,Nat.lt_succ_self n,max_eq_right h⟩
    rw [max_eq_left h] at e ⊢
    obtain ⟨k,hk,a⟩ := ih e
    exact ⟨k,hk.trans (Nat.lt_succ_self n),a⟩

theorem monotone (r : ℕ → X → ℝ) (t : ℝ) : Monotone (event r t) :=
  fun _ _ a x hx => lt_of_lt_of_le hx (growing r t x a)

variable [MeasurableSpace X] {μ : Measure X} {P : (X → ℝ) → X → ℝ}

theorem measurable (o : Orbit μ P r) (t : ℝ) (N : ℕ) : Measurable (peak r t N) := by
  induction N with
  | zero => exact measurable_const
  | succ n ih => exact ih.max (Forward.measurable o t (n+1))

theorem measurable_event (o : Orbit μ P r) (t : ℝ) (N : ℕ) : MeasurableSet (event r t N) :=
  measurableSet_lt measurable_const (measurable o t N)

variable [IsFiniteMeasure μ]

theorem integrable (o : Orbit μ P r) (t : ℝ) (N : ℕ) : Integrable (peak r t N) μ := by
  induction N with
  | zero => exact integrable_const 0
  | succ n ih => exact ih.sup (Forward.integrable o t (n+1))

theorem pointwise (p : Stationary μ P) (o : Orbit μ P r) (t : ℝ) (N : ℕ) :
    ∀ᵐ x ∂μ, peak r t N x ≤
      r 0 x - (event r t N).indicator (fun _ => t) x + P (peak r t N) x := by
  have nn := p.mono (integrable_const 0) (integrable o t N)
    (ae_of_all _ fun x => nonneg r t N x)
  have compare : ∀ᵐ x ∂μ, ∀ k, k < N → P (partialSum r t k) x ≤ P (peak r t N) x := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases h : k < N
    · have a := p.mono (Forward.integrable o t k) (integrable o t N)
        (ae_of_all _ fun x => contains h.le x)
      filter_upwards [a] with x ax using fun _ => ax
    exact ae_of_all _ fun _ hk => (h hk).elim
  filter_upwards [o.nonneg,nn,p.constants 0,compare,ae_all_iff.mpr (Forward.recur p o t)]
    with x h0 hn hc h s
  by_cases e : x ∈ event r t N
  · obtain ⟨k,hk,eq⟩ := attain e
    rw [Set.indicator_of_mem e,eq,s k]
    exact add_le_add_right (h k hk) _
  rw [Set.indicator_of_notMem e,sub_zero]
  have a : peak r t N x ≤ 0 := le_of_not_gt e
  exact a.trans (add_nonneg h0 (hc.symm.trans_le hn))

end SliceOscillations.Averages.Envelope
