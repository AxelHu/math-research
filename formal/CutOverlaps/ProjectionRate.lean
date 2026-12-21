import CutOverlaps.BoundaryInfo

/-! The projection entropy is the limit of block information
per letter. The cost of the actual product dominates it even
when many spellings represent the same product. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)

theorem reads_future : (s.observed meas).future := by
  intro x y eq
  change s.point x = s.point y
  apply dist_le_zero.mp
  have h : s.coding.within x y 0 := by
    intro i
    rw [s.coding.future x y eq,sub_self,abs_zero]
  simpa using s.lower x y _ le_rfl h

variable [CompactSpace X] [BorelSpace X] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (inj : ∀ a, Function.Injective (f a).map) (p : Process A)

include inj in
theorem info_eq (n : ℕ) :
    (s.observed meas).pointInfo p n =
      n*(s.observed meas).projection p + (s.observed meas).tailInfo p n := by
  rw [←s.telescope meas inj p n,pointInfo,increment,tailInfo]
  ring

include inj in
theorem info_limit :
    Tendsto (fun n => (s.observed meas).pointInfo p n / n) atTop
      (𝓝 ((s.observed meas).projection p)) := by
  have q := (tendsto_const_nhds (x := (s.observed meas).projection p)).add
    ((s.observed meas).tail_limit p (s.reads_future meas))
  rw [add_zero] at q
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n:ℝ) ≠ 0 := by positivity
  rw [s.info_eq meas inj p n,add_div,mul_div_cancel_left₀ _ nz]

include inj in
theorem projection_nonneg : 0 ≤ (s.observed meas).projection p := by
  apply ge_of_tendsto' (s.info_limit meas inj p)
  exact fun _ => div_nonneg (sub_nonneg.mpr ((s.observed meas).alone_le p _))
    (Nat.cast_nonneg _)

include inj in
theorem cost_product (P : Cells (Path A)) (n : ℕ) :
    (s.observed meas).cost p.law P (productLabel f n) =
      ((s.observed meas).moved n).cost p.law P (productLabel f n) := by
  let choose (a : range (multiply f n)) : Word A n := block 0 n (Classical.choose a.property)
  let label (x : Path A) := choose ⟨multiply f n x,mem_range_self x⟩
  let a (w : Word A n) := multiply f n (extend w)
  have eq (x : Path A) : a (label x) = multiply f n x := by
    let y : range (multiply f n) := ⟨multiply f n x,mem_range_self x⟩
    have r := Classical.choose_spec y.property
    exact (multiply_depends f n (read_extend (block 0 n (Classical.choose y.property)))).trans r
  refine Observation.branch_eq p.law P label
    (fun x y h => congrArg choose (Subtype.ext ((product_eq f n x y).mp h)))
    (fun w => (a w).map) (fun w => ((a w).map.continuous.isClosedEmbedding
      (injective_word inj n (extend w))).measurableEmbedding) ?_
  intro x
  dsimp only
  rw [eq]
  exact (s.word n x).symm

include inj in
theorem projection_block (n : ℕ) :
    n*(s.observed meas).projection p ≤ entropyOf p (productLabel f n) := by
  have seen : (words A n).refines (productLabel f n) :=
    fun x y h => (product_eq f n x y).mpr (multiply_depends f n h)
  rw [←s.telescope meas inj p n,increment,Observation.decompose _ p seen,
    Observation.decompose _ p seen,s.cost_product meas inj p,add_sub_add_right_eq_sub]
  exact (sub_le_self _ ((s.observed meas).alone_nonneg p _)).trans
    (((s.observed meas).moved n).alone_le p _)

include inj in
theorem projection_rate :
    (s.observed meas).projection p ≤ rateOf f p := by
  apply ge_of_tendsto (rate_limit f p)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
    ((mul_comm _ _).le.trans (s.projection_block meas inj p n))

end CutOverlaps.Phase.Presentation
