import CutOverlaps.Delay
import CutOverlaps.Forest
import CutOverlaps.MeasureComparison
import CutOverlaps.PairBudgetTree
import CutOverlaps.PairResidualEntropy
import CutOverlaps.PairSliceDisk
import CutOverlaps.RotationQuotients
import CutOverlaps.SliceChain
import CutOverlaps.StepProfit

/-! Per-child data processing. A different event of the one common
observation may be used at each child. The observation itself does
not enter the history of answers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D C E : Set Ω} {O P Q W : Cells Ω}


theorem divergence_coarse (hD : MeasurableSet D) (hC : MeasurableSet C)
    (sub : C ⊆ D) (read : O.refines P) :
    divergence μ P C D ≤ divergence μ O C D := by
  have eq (x : Ω) : score μ D O (blank Ω) x =
      score μ D P (blank Ω) x + score μ D O P x := by
    rw [score,score,score,pair_unit,pair_unit,Cells.pair_comm P,absorbed read]
    ring
  have chain := slice_chain μ hC P O (blank Ω)
  rw [Cells.pair_comm P,absorbed read,pair_unit] at chain
  have le := predict μ hC hD sub O (show P.refines P from fun _ => Subset.rfl)
  unfold divergence
  rw [funext eq,integral_add (score_integrable _ _ _ _).integrableOn
    (score_integrable _ _ _ _).integrableOn,chain]
  linarith only [le]

theorem local_binary (hC : MeasurableSet C) (hE : MeasurableSet E) :
    entropy μ C (flag E hE) (blank Ω) ≤ μ.real C := by
  have h := binary_bound (μ.restrict C) _ (blank Ω) (flag_size hE)
  rw [entropy,setIntegral_univ,Measure.real,Measure.restrict_apply_univ] at h
  refine le_trans (le_of_eq ?_) h
  unfold entropy
  apply setIntegral_congr_fun hC
  intro x _
  simp only [score,pointCost,univ_inter,measureReal_def,
    Measure.restrict_apply ((blank Ω).meas x),
    Measure.restrict_apply (((blank Ω).pair (flag E hE)).meas x),inter_comm]

theorem edge_test (hD : MeasurableSet D) (hC : MeasurableSet C)
    (sub : C ⊆ D) (hE : MeasurableSet E) (read : O.refines (flag E hE)) :
    μ.real (C ∩ E) * (bits (μ.real (D ∩ E)) - bits (μ.real D)) - μ.real C ≤
      divergence μ O C D := by
  apply le_trans _ (divergence_coarse μ hD hC sub read)
  rw [divergence,flag_row μ hC hE]
  refine sub_le_sub (le_add_of_nonneg_right ?_) (local_binary μ hC hE)
  rcases (show 0 ≤ μ.real (C ∩ Eᶜ) from measureReal_nonneg).eq_or_lt with h|h
  · rw [←h,zero_mul]
  have p := h.trans_le (measureReal_mono (inter_subset_inter sub Subset.rfl))
  exact mul_nonneg h.le (sub_nonneg.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log p (measureReal_mono inter_subset_left))) log_two_pos.le))

def edgeCost (μ : Measure Ω) (D C : Set Ω) :=
  μ.real C * (bits (μ.real C) - bits (μ.real D))

theorem edge_gain (hD : MeasurableSet D) (hC : MeasurableSet C) (sub : C ⊆ D)
    (hE : MeasurableSet E) (read : O.refines (flag E hE)) {α κ : ℝ} (a : 0 ≤ α)
    (good : α * μ.real C ≤ μ.real (C ∩ E))
    (large : 2 ≤ α * (κ * (bits (μ.real C) - bits (μ.real D))))
    (rare : κ * (bits (μ.real C) - bits (μ.real D)) ≤
      bits (μ.real (D ∩ E)) - bits (μ.real D)) :
    α * κ / 2 * edgeCost μ D C ≤ divergence μ O C D := by
  have nn : 0 ≤ κ * (bits (μ.real C) - bits (μ.real D)) := by
    by_contra! neg
    exact (not_lt_of_ge large) ((mul_nonpos_of_nonneg_of_nonpos a neg.le).trans_lt (by norm_num))
  have low := mul_le_mul good rare nn measureReal_nonneg
  apply le_trans _ (edge_test μ hD hC sub hE read)
  unfold edgeCost
  linarith only [low,mul_le_mul_of_nonneg_right large (show 0 ≤ μ.real C from measureReal_nonneg)]


end CutOverlaps.Dictionary.MetricCode
end

/-! Conditional information left in a point observation after a report.
The bound is uniform in the finite reading and survives adding a cheap
side observation and refining the report by any function of the word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] (p : Process A)
    (Y : Observation (Path A) X) {F Q W : Cells (Path A)}

theorem point_remaining (wf : W.refines F) (R : Cells X) :
    cmi p.law W (Y.read R) F ≤ entropyOf p W - Y.alone p W - entropyOf p F + Y.alone p F := by
  have e := swap_cost p W F
  rw [price_zero p wf,add_zero] at e
  have up := Y.cost_le p.law W F R
  rw [cmi,Y.decompose p wf]
  linarith only [e,up]

theorem point_refined (wq : W.refines Q) (qf : Q.refines F) (R : Cells X)
    (G : Cells (Path A)) :
    cmi p.law W ((Y.read R).pair G) Q ≤
      entropyOf p W - Y.alone p W - entropyOf p F + Y.alone p F + entropyOf p G := by
  have h := cmi_given (X := W) (Y := Y.read R) (F := Q) (R := F) p.law
    ((Cells.snd _ _).trans wq)
  rw [Cells.pair_comm,absorbed qf] at h
  rw [cmi_chain]
  refine add_le_add (h.trans (point_remaining p Y (wq.trans qf) R)) ?_
  rw [cmi_symm]
  exact (cmi_le_entropy p.law G _ _).trans (conditional_le p _ _)


end CutOverlaps.Dictionary.MetricCode
end

/-! A single finite observation of the actual coded point recovers
the natural cell up to a linear-size list, uniformly over all words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)



def sourcePoint : Observation (Path A) (Disk K) :=
  ⟨point r norm,point_measurable r norm⟩

theorem read_lists {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Y : Observation Ω X) (W : Cells Ω) (U : Set Ω → Set X) (m : ℕ)
    (meas : ∀ S, MeasurableSet (U S)) (self : ∀ x, Y.value x ∈ U (W.atPoint x))
    (small : ∀ y, ∃ t : Finset (Set Ω), t.card ≤ m ∧
      ∀ S ∈ W.parts, Y.value y ∈ U S → S ∈ t) :
    ∃ R, Lists W (Y.read R) m := by
  let f := fun S => Cells.flag (U S) (meas S)
  obtain ⟨R,hR⟩ := Observation.common_reading f W.parts
  refine ⟨R,?_⟩
  intro y
  obtain ⟨t,card,ht⟩ := small y
  refine ⟨t,card,?_⟩
  intro x hx
  have part : W.atPoint x ∈ W.parts := W.finite.mem_toFinset.mpr (mem_range_self x)
  have rev : Y.value y ∈ R.atPoint (Y.value x) := by
    rw [R.stable (show Y.value x ∈ R.atPoint (Y.value y) from hx)]
    exact R.mem _
  have hit := hR _ part (Y.value x) rev
  apply ht _ part
  simp only [f,Cells.flag,if_pos (self x)] at hit
  exact hit

theorem point_list (n : ℕ) :
    ∃ R, Lists (Natural.word s c n) ((sourcePoint r norm).read R) (Natural.multiplicity r n) := by
  let B (x : Path A) : Set (Disk K) := Subtype.val ⁻¹'
    Metric.ball (Natural.code r norm x) (period (Natural.L s n x))
  let U (S : Set (Path A)) := ⋃ x ∈ S, B x
  have meas (S : Set (Path A)) : MeasurableSet (U S) := by
    apply IsOpen.measurableSet
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      Metric.isOpen_ball.preimage continuous_subtype_val
  apply read_lists (sourcePoint r norm) _ U _ meas
  · intro x
    apply mem_iUnion₂.mpr
    refine ⟨x,(Natural.word s c n).mem x,?_⟩
    change Natural.code r norm x ∈ Metric.ball (Natural.code r norm x) (period (Natural.L s n x))
    exact Metric.mem_ball_self (period_pos (Natural.L s n x))
  intro y
  refine ⟨Finset.univ.image (Natural.cellsNear r norm n y),Finset.card_image_le.trans ?_,?_⟩
  · simp [Natural.multiplicity]
  intro S hS hit
  obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (show point r norm y ∈ ⋃ x ∈ S, B x from hit)
  change Natural.code r norm y ∈ Metric.ball (Natural.code r norm z) (period (Natural.L s n z)) at near
  obtain ⟨v,eq⟩ := Natural.nearby r norm n z y near
  rw [←(Natural.word s c n).eq_of_mem hS hz]
  refine Finset.mem_image.mpr ⟨v,Finset.mem_univ _,eq.trans ?_⟩
  exact Set.ext fun a => (Natural.word_at s c n z a).symm

theorem source_cost (n : ℕ) :
    (sourcePoint r norm).alone p (Natural.word s c n) ≤ bits (1 / Natural.multiplicity r n) := by
  obtain ⟨R,h⟩ := point_list r norm n
  have d := h.price p.law (by unfold Natural.multiplicity; positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul] at d
  exact ((sourcePoint r norm).alone_read p (Natural.word s c n) R).trans d


end CutOverlaps.Dictionary.MetricCode
end

/-! Each child may either be tested or charged as an exception.
The displayed coefficient is independent of the number of children. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {D C E : Set Ω} {O P Q W : Cells Ω}


def Tested (μ : Measure Ω) (O : Cells Ω) (α κ : ℝ) (D C : Set Ω) :=
  ∃ E : Set Ω, ∃ hE : MeasurableSet E, O.refines (flag E hE) ∧
    α * μ.real C ≤ μ.real (C ∩ E) ∧
    2 ≤ α * (κ * (bits (μ.real C) - bits (μ.real D))) ∧
    κ * (bits (μ.real C) - bits (μ.real D)) ≤ bits (μ.real (D ∩ E)) - bits (μ.real D)

def rowFee (P Q : Cells Ω) (fee : Set Ω → Set Ω → ℝ) :=
  ∑ D ∈ P.parts, ∑ U ∈ Q.parts, fee D U

theorem layer_price (P Q O : Cells Ω) (γ : ℝ) (fee : Set Ω → Set Ω → ℝ)
    (charge : ∀ D ∈ P.parts, ∀ U ∈ Q.parts,
      γ * edgeCost μ D (D ∩ U) ≤ divergence μ O (D ∩ U) D + fee D U) :
    γ * entropy μ univ Q P ≤ cmi μ Q O P + rowFee P Q fee := by
  rw [parent_information,rowFee,←Finset.sum_add_distrib,Decision.entropy_base,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun D hd => ?_
  have meas := P.part_meas hd
  rw [profit_sum μ meas,←Finset.sum_add_distrib,entropy,
    score_row μ Q (blank Ω) meas D univ (fun x _ => blank_at x),inter_univ,Finset.mul_sum]
  exact Finset.sum_le_sum (charge D hd)

theorem tested_layer (P Q O : Cells Ω) {α κ : ℝ} (pos : 0 ≤ α)
    (fee : Set Ω → Set Ω → ℝ)
    (charge : ∀ D ∈ P.parts, ∀ U ∈ Q.parts,
      (Tested μ O α κ D (D ∩ U) ∧ 0 ≤ fee D U) ∨
      α * κ / 2 * edgeCost μ D (D ∩ U) ≤ fee D U) :
    α * κ / 2 * entropy μ univ Q P ≤ cmi μ Q O P + rowFee P Q fee := by
  apply layer_price
  intro D hd U hu
  have md := P.part_meas hd
  have mc := md.inter (Q.part_meas hu)
  rcases charge D hd U hu with ⟨⟨E,mE,read,good,big,rare⟩,nn⟩|paid
  · exact (edge_gain μ md mc inter_subset_left mE read pos good big rare).trans
      (le_add_of_nonneg_right nn)
  exact paid.trans (le_add_of_nonneg_left (divergence_nonneg μ md mc inter_subset_left O))


end CutOverlaps.Dictionary.MetricCode
end

/-! Both the full point information and the entropy of the natural
word have slope dχ. Conditioned on the point the latter costs o(n). -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)



theorem source_slope :
    Tendsto (fun n : ℕ => (sourcePoint r norm).pointInfo p n / n) atTop
      (𝓝 (dim r norm p * Natural.chi p s)) := by
  obtain ⟨T,h⟩ := finite_directions K
  let Y := sourcePoint r norm
  have eq : Y.projection p / Natural.chi p s = dim r norm p := dimension_eq r norm p h
  rw [← (div_eq_iff (positive_clock p r).ne').mp eq]
  exact (view r norm h).info_limit (point_measurable r norm) (injective norm) p

theorem source_hidden :
    Tendsto (fun n : ℕ => (sourcePoint r norm).alone p (Natural.word s c n) / n)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (div_nonneg ((sourcePoint r norm).alone_nonneg p _) (Nat.cast_nonneg n)),?_⟩
  intro b hb
  obtain ⟨ε,hε,small⟩ := exists_between hb
  have grow : 1 < Real.exp (ε * Real.log 2) :=
    Real.one_lt_exp_iff.mpr (mul_pos hε (Real.log_pos (by norm_num)))
  filter_upwards [Natural.subexponential r grow,eventually_gt_atTop 0] with n low pos
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr pos
  have mp : (0:ℝ) < Natural.multiplicity r n := by unfold Natural.multiplicity; positivity
  have B := Real.log_le_log mp low
  rw [Real.log_pow,Real.log_exp] at B
  apply lt_of_le_of_lt _ small
  apply (div_le_iff₀ hn).mpr
  refine (source_cost r norm p n).trans ?_
  rw [bits,one_div,Real.log_inv,neg_neg]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  exact B.trans_eq (by ring)

def remaining (n : ℕ) :=
  (sourcePoint r norm).pointInfo p n - Natural.charge s c p n +
    (sourcePoint r norm).alone p (Natural.word s c n)

theorem remaining_zero (hp : p.Positive) :
    Tendsto (fun n : ℕ => remaining r norm p n / n) atTop (𝓝 0) := by
  have lim := ((source_slope r norm p).sub
    (Natural.mean_equation hp (dim_spec r norm p).pointwise)).add (source_hidden r norm p)
  rw [sub_self,add_zero] at lim
  exact lim.congr fun n => by dsimp only [remaining]; rw [←sub_div,←add_div]


end CutOverlaps.Dictionary.MetricCode
end

/-! The entire bridge is observed. Its entropy remains o(n) for
every sublinear bridge schedule, without a mixing-rate assumption. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

def gap (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (n g : ℕ) :=
  (words A g).pull (shift n) (measurable_shift _)

theorem gap_entropy (n g : ℕ) :
    entropyOf p (gap A n g) ≤ (g : ℝ) * (Real.log (Fintype.card A) / Real.log 2) := by
  have list : Lists (words A g) (trivialCells A) (Fintype.card (Word A g)) := by
    intro _
    let cell := fun w : Word A g => {x | block 0 g x = w}
    refine ⟨Finset.univ.image cell,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    exact fun y _ => Finset.mem_image.mpr ⟨block 0 g y,Finset.mem_univ _,rfl⟩
  rw [gap,entropy_shift]
  refine (list.price p.law Fintype.card_pos MeasurableSet.univ).trans_eq ?_
  rw [probReal_univ,one_mul,bits,show Fintype.card (Word A g) = (Fintype.card A)^g by
    change Fintype.card (Fin g → A) = _
    rw [Fintype.card_fun,Fintype.card_fin]]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow,mul_div_assoc]

theorem gap_zero {g : ℕ → ℕ} (short : Information.Short g) :
    Tendsto (fun n : ℕ => entropyOf p (gap A n (g n)) / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (div_nonneg (entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg n)),?_⟩
  intro b hb
  filter_upwards [short.charge (Real.log (Fintype.card A) / Real.log 2) (half_pos hb),
    eventually_gt_atTop 0] with n low pos
  apply lt_of_le_of_lt _ (half_lt_self hb)
  rw [div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm]
  exact (gap_entropy p n (g n)).trans low

theorem usual_short (b : ℕ) :
    Information.Short (fun n => 2 * (Nat.sqrt n + 1) + 3 * b) := by
  apply Information.Short.plus (N := 3 * b) (m := fun n => 2 * (Nat.sqrt n + 1))
  intro ε pos
  filter_upwards [Information.sqrt_short _ (half_pos pos)] with n h
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h]


end CutOverlaps.Dictionary.MetricCode
end

/-! A single observation budget, uniform over all finite point tests,
all more informative initial word records, and all test laws with
bounded density. No test or preliminary choice of resolution appears
in the remaining entropy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)



def allowance (g : ℕ → ℕ) (D : ℝ) (n : ℕ) :=
  D * (remaining r norm p n + entropyOf p (gap A n (g n)) + 1 / Real.log 2)

theorem allowance_small (hp : p.Positive) {g : ℕ → ℕ} (short : Information.Short g) (D : ℝ) :
    Tendsto (fun n : ℕ => allowance r norm p g D n / n) atTop (𝓝 0) := by
  have c : Tendsto (fun n : ℕ => 1 / Real.log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (((remaining_zero r norm p hp).add (gap_zero p short)).add c).const_mul D
  rw [zero_add,zero_add,mul_zero] at lim
  exact lim.congr fun n => by dsimp only [allowance]; rw [←add_div,←add_div,mul_div_assoc]

theorem budget (g : ℕ → ℕ) {D : ℝ} (nn : 0 ≤ D) (n : ℕ)
    {ν : Measure (Path A)} [IsFiniteMeasure ν] (dom : Dominates p.law ν D)
    {Q O : Cells (Path A)} (initial : (words A n).refines Q)
    (fine : Q.refines (Natural.word s c n)) (R : Cells (Disk K))
    (read : (((sourcePoint r norm).read R).pair (gap A n (g n))).refines O) :
    cmi ν (words A n) O Q ≤ allowance r norm p g D n := by
  have up := point_refined p (sourcePoint r norm) initial fine R (gap A n (g n))
  have cond := cmi_right (X := words A n) (R := Q) p.law ((Cells.snd _ _).trans read)
  exact (cmi_comparison nn dom _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (cond.trans up) le_rfl) nn)

theorem uniform_budget (hp : p.Positive) {g : ℕ → ℕ} (short : Information.Short g)
    {D ε : ℝ} (nn : 0 ≤ D) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure (Path A)) [IsFiniteMeasure ν], Dominates p.law ν D →
      ∀ Q O : Cells (Path A), (words A n).refines Q → Q.refines (Natural.word s c n) →
      ∀ R : Cells (Disk K), (((sourcePoint r norm).read R).pair (gap A n (g n))).refines O →
      cmi ν (words A n) O Q ≤ ε * n := by
  filter_upwards [(allowance_small r norm p hp short D).eventually_lt_const pos,
    eventually_gt_atTop 0] with n h big
  intro ν _ dom Q O initial fine R read
  exact (budget r norm p g nn n dom initial fine R read).trans
    ((div_lt_iff₀ (Nat.cast_pos.mpr big)).mp h).le


end CutOverlaps.Dictionary.MetricCode
end

/-! A good part of the word marginal suffices. The excluded part pays
only its mass times n log₂|A| plus a universal mixture constant. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {W X F : Cells Ω}

def covers (W : Cells Ω) (μ ν : Measure Ω) :=
  ∀ S : Set Ω, MeasurableSet S → (∀ x ∈ S, W.atPoint x ⊆ S) → μ.real S ≤ ν.real S

theorem covers.price (h : covers W μ ν) (x : W.refines X) (f : W.refines F) :
    entropy μ univ X F ≤ entropy ν univ X F := by
  apply entropy_local
  intro U hu V hv
  apply h _ ((F.part_meas hu).inter (X.part_meas hv))
  intro y hy
  rw [←F.eq_of_mem hu hy.1,←X.eq_of_mem hv hy.2]
  exact fun _ hit => ⟨f y hit,x y hit⟩

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A]

theorem spelling_cost (μ : Measure (Path A)) [IsFiniteMeasure μ]
    {n : ℕ} {X : Cells (Path A)} (x : (words A n).refines X) (F : Cells (Path A)) :
    entropy μ univ X F ≤ μ.real univ * (n * (Real.log (Fintype.card A) / Real.log 2)) := by
  have list : Lists X F (Fintype.card (Word A n)) := by
    intro _
    let cell := fun w : Word A n => X.atPoint (extend w)
    refine ⟨Finset.univ.image cell,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    exact fun y _ => Finset.mem_image.mpr
      ⟨block 0 n y,Finset.mem_univ _,X.stable (x y (read_extend (block 0 n y)))⟩
  refine (list.price μ Fintype.card_pos MeasurableSet.univ).trans_eq ?_
  rw [bits,show Fintype.card (Word A n) = (Fintype.card A)^n by
    change Fintype.card (Fin n → A) = _
    rw [Fintype.card_fun,Fintype.card_fin]]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow,mul_div_assoc]

theorem discard (p : Process A) {n : ℕ} {X F : Cells (Path A)}
    (x : (words A n).refines X) (f : (words A n).refines F)
    {μ ν : Measure (Path A)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (sub : μ ≤ p.law) (cover : covers (words A n) μ ν) :
    entropy p.law univ X F ≤ entropy ν univ X F +
      (p.law - μ).real univ * (n * (Real.log (Fintype.card A) / Real.log 2)) + 1 / Real.log 2 := by
  have h := entropy_upper (p.law - μ) μ X F
  rw [Measure.sub_add_cancel_of_le sub,probReal_univ,add_comm (entropy (p.law - μ) _ _ _)] at h
  exact h.trans (add_le_add (add_le_add (cover.price x f)
    (spelling_cost (p.law - μ) x F)) le_rfl)


end CutOverlaps.Dictionary.MetricCode
end

/-! The only external costs of a refinement are its initial excess,
the discarded word mass, and the total of the exceptional charges. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)



theorem resolution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Q F X Z : Cells Ω} (front : Q.refines F) (last : Z.refines X) :
    entropy μ univ X F ≤ entropy μ univ Q F + entropy μ univ Z Q := by
  have b := balance μ univ Q F X
  rw [Cells.pair_comm F,absorbed front] at b
  have e := balance μ univ Z Q X
  have k : (Q.pair Z).refines X := (Cells.snd _ _).trans last
  have zero : entropy μ univ X (Q.pair Z) = 0 := by
    simp only [entropy,score,absorbed k,sub_self,integral_zero]
  rw [zero] at e
  linarith only [b,e,entropy_nonneg μ MeasurableSet.univ Q (F.pair X),
    entropy_nonneg μ MeasurableSet.univ Z (Q.pair X)]

structure Trial (r : ClockRange s) (norm : Layout.normalized s c)
    (p : Process A) (V : Plane K) (g : ℕ → ℕ) (D γ : ℝ) (n : ℕ) where
  keep : Measure (Path A)
  law : Measure (Path A)
  [keepFinite : IsFiniteMeasure keep]
  [lawFinite : IsFiniteMeasure law]
  sub : keep ≤ p.law
  cover : covers (words A n) keep law
  density : Dominates p.law law D
  observe : Cells (Path A)
  capture : ∃ R, (((sourcePoint r (normalized norm V)).read R).pair
    (gap A n (g n))).refines observe
  history : ℕ → Cells (Path A)
  depth : ℕ
  initial : (words A n).refines (history 0)
  fine : (history 0).refines (Natural.word s (offsets c V) n)
  nest : ∀ i < depth, (history (i+1)).refines (history i)
  last : (words A n).refines (history depth)
  solved : (history depth).refines (productLabel (induced s c V) n)
  fee : ℕ → ℝ
  step : ∀ i < depth, γ * entropy law univ (history (i+1)) (history i) ≤
    cmi law (history (i+1)) observe (history i) + fee i

attribute [instance] Trial.keepFinite Trial.lawFinite

namespace Trial
variable {r : ClockRange s} {norm : Layout.normalized s c} {p : Process A}
    {V : Plane K} {g : ℕ → ℕ} {D γ : ℝ} {n : ℕ}
    (t : Trial r norm p V g D γ n)

def initialCost := entropy t.law univ (t.history 0) (Natural.word s (offsets c V) n)

def rejected := ∑ i ∈ Finset.range t.depth, t.fee i

def lost := (p.law - t.keep).real univ * (Real.log (Fintype.card A) / Real.log 2)

theorem bill (nn : 0 ≤ D) (pos : 0 < γ) :
    residual s c p V n ≤ t.initialCost + (allowance r (normalized norm V) p g D n +
      t.rejected) / γ + t.lost * n + 1 / Real.log 2 := by
  obtain ⟨R,read⟩ := t.capture
  have obs := budget r (normalized norm V) p g nn n t.density t.initial t.fine R read
  have tree := tree_price t.law t.observe t.history t.depth t.nest t.last t.fee t.step
  have h := (discard p (t.last.trans t.solved) (t.initial.trans t.fine) t.sub t.cover).trans
    (add_le_add (add_le_add (resolution t.law t.fine t.solved) le_rfl) le_rfl)
  unfold residual initialCost lost rejected
  refine h.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) (le_of_eq ?_)) le_rfl)
  · rw [le_div_iff₀ pos,mul_comm]
    exact tree.trans (add_le_add obs le_rfl)
  ring

end Trial

end CutOverlaps.Dictionary.MetricCode
end

/-! The scales may be chosen on arbitrary cofinal subsequences, such
as exact multiples of a preliminary block length. The bridge and density
parameters may depend on the target tolerance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)



def available (r : ClockRange s) (norm : Layout.normalized s c) (p : Process A)
    (V : Plane K) :=
  ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℕ) (D γ : ℝ), Information.Short g ∧ 0 ≤ D ∧ 0 < γ ∧
    ∀ m : ℕ, ∃ n ≥ m, ∃ t : Trial r norm p V g D γ n,
      t.initialCost ≤ ε * n ∧ t.rejected ≤ γ * (ε * n) ∧ t.lost ≤ ε

theorem available.cheap {V : Plane K} (hp : p.Positive) (plan : available r norm p V) :
    cheap s c p V := by
  intro ε pos m
  let a := ε / 5
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨g,D,γ,short,nn,live,find⟩ := plan a pa
  have low := (allowance_small r (normalized norm V) p hp short D).eventually_lt_const
    (mul_pos live pa)
  have z : Tendsto (fun n : ℕ => 1 / Real.log 2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,ok⟩ := eventually_atTop.mp
    ((low.and (z.eventually_lt_const pa)).and (eventually_gt_atTop 0))
  obtain ⟨n,high,t,initial,fees,lost⟩ := find (max m N)
  obtain ⟨⟨upper,one⟩,big⟩ := ok n ((le_max_right _ _).trans high)
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr big
  have first := (div_lt_iff₀ pn).mp upper
  have second := (div_lt_iff₀ pn).mp one
  have both : (allowance r (normalized norm V) p g D n + t.rejected) / γ ≤ 2 * (a * n) := by
    rw [div_le_iff₀ live]
    linarith only [first,fees]
  have loss := mul_le_mul_of_nonneg_right lost pn.le
  refine ⟨n,(le_max_left _ _).trans high,(t.bill nn live).trans ?_⟩
  unfold a at initial both loss second
  linarith only [initial,both,loss,second]

include norm in
theorem span_of_trials (contract : ∀ a, (s a).ratio < 1) (hp : p.Positive)
    {L : Plane K} (l : invariant s L) {b : A → Space K} (into : ∀ i, b i ∈ L)
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    (build : ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
      0 < rateOf (normalRotation v) p → strictAbove r norm p V → available r norm p V) :
    onSpan l into p :=
  (onSpan_packets contract p hp l into r norm pos eq).mpr fun V le v dim high strict =>
    available.cheap r norm p hp (build V le v dim high strict)


end CutOverlaps.Dictionary.MetricCode
end
