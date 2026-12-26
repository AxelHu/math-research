import CutOverlaps.HistoryStageTests
import CutOverlaps.HistoryTrialResult
import CutOverlaps.PacketGainReuseCheap
import CutOverlaps.PacketGainReuseWindow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The pressure target used elsewhere includes an exponential lower mass bound.
For a freely sampled packet the only requirements on the weights are nonnegativity
and total mass one on the distinct products. The off-support values are ignored. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open scoped Classical ENNReal
namespace DistinctPressure.Pressure.System

variable {α : Type*} [Monoid α] {S : System α} {n : ℕ} {w : α → ℝ}

structure Weights (S : System α) (n : ℕ) (w : α → ℝ) : Prop where
  nonneg : ∀ x ∈ S.maps n, 0 ≤ w x
  total : ∑ x ∈ S.maps n, w x = 1

theorem Target.weights (h : S.Target n w) : S.Weights n w :=
  ⟨fun _ p => (h.positive p).le,h.total⟩

theorem Weights.nn (h : S.Weights n w) (x : Scale.Support S n) : 0 ≤ Scale.law S n w x :=
  h.nonneg x x.property

theorem Weights.sum (h : S.Weights n w) : ∑ x, Scale.law S n w x = 1 := by
  rw [← h.total]
  exact Finset.sum_attach (S.maps n) w

theorem Weights.entropy_upper (h : S.Weights n w) :
    entropy (S.maps n) w ≤ bits S.letters.card * n := by
  have bound := gain_le (S.maps_nonempty n) (fun _ h => S.scale_pos h) h.nonneg h.total 0
  rw [zero_mul, sub_zero] at bound
  exact bound.trans ((S.bits_Z_upper le_rfl n).trans_eq (mul_comm _ _))

def Weights.pmf (h : S.Weights n w) : PMF (Scale.Support S n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (Scale.law S n w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.nn i),h.sum, ENNReal.ofReal_one])

def Weights.law [MeasurableSpace (Scale.Support S n)] (h : S.Weights n w) :
    Measure (Scale.Support S n) := h.pmf.toMeasure

instance [MeasurableSpace (Scale.Support S n)] (h : S.Weights n w) :
    IsProbabilityMeasure h.law := by
  unfold Weights.law
  infer_instance

theorem Weights.atom [MeasurableSpace (Scale.Support S n)]
    [MeasurableSingletonClass (Scale.Support S n)] (h : S.Weights n w)
    (x : Scale.Support S n) : h.law.real {x} = Scale.law S n w x := by
  rw [measureReal_def,Weights.law,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (h.nn x)

end DistinctPressure.Pressure.System
end

/-! Entropy order on a finite support including zero masses. The estimates retain
the support size bound without normalizing a negligible event. -/

noncomputable section
open Finset
open scoped Classical
namespace DistinctPressure.CollisionSum

variable {X V C : Type*} [Fintype X] {p : X → ℝ}

theorem mass_positive (hp : ∀ x, 0 ≤ p x) (v : X → V) (x : X) (positive : 0 < p x) :
    0 < mass p v x :=
  lt_of_lt_of_le positive (single_le_sum (fun y _ => hp y)
    (mem_filter.mpr ⟨mem_univ x, rfl⟩))

theorem entropy_order (hp : ∀ x, 0 ≤ p x) {v : X → V} {c : X → C}
    (he : ∀ x y, v y = v x → c y = c x) : entropy p c ≤ entropy p v := by
  unfold entropy
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply neg_le_neg
  refine sum_le_sum fun x _ => ?_
  rcases (hp x).eq_or_lt with zero | pos
  · rw [← zero,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ pos.le
  apply Real.log_le_log (mass_positive hp v x pos)
  exact sum_le_sum_of_subset_of_nonneg
    (fun y hy => mem_filter.mpr ⟨mem_univ y, he x y (mem_filter.mp hy).2⟩)
    (fun y _ _ => hp y)

end DistinctPressure.CollisionSum

namespace DistinctPressure.PacketGain
variable {α : Type*} [Monoid α] {S : Pressure.System α} {n : ℕ} {w : α → ℝ}

theorem weight_bounds {X : Type*} (h : S.Weights n w) (v : Scale.Support S n → X) :
    0 ≤ CollisionSum.entropy (Scale.law S n w) v ∧
      CollisionSum.entropy (Scale.law S n w) v ≤ Pressure.bits S.letters.card * n := by
  have hzero : CollisionSum.entropy (Scale.law S n w) (fun _ => ()) = 0 := by
    have e (x : Scale.Support S n) : CollisionSum.mass (Scale.law S n w) (fun _ => ()) x = 1 := by
      unfold CollisionSum.mass
      refine Eq.trans ?_ h.sum
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y
      simp
    simp only [CollisionSum.entropy,e,Real.log_one,mul_zero,Finset.sum_const_zero,neg_zero,zero_div]
  constructor
  · rw [← hzero]
    exact CollisionSum.entropy_order h.nn fun _ _ _ => rfl
  refine (CollisionSum.entropy_order h.nn (v := id) (fun _ _ eq => congrArg v eq)).trans ?_
  rw [Scale.law_entropy]
  exact h.entropy_upper

end DistinctPressure.PacketGain
end

/-! The three-segment sample with the same render map as PacketGainReuseSample. The only change in its distribution is that the last independent coordinate can have arbitrary zero atoms. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

def drawWeighted : Source K :=
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := row_prob o m
  wordSource G analytic h ((s.ν.prod (Clock.row o m)).prod law.law)
    (fun a => (s.render r a.1.1 a.1.2 a.2).length)
    (fun a => (s.render r a.1.1 a.1.2 a.2).value)
    (fun a => s.actual r hn a.1.1 a.1.2 a.2)
    (m*o.slots) (Nat.mul_pos hm o.pos)

local notation "Q" => s.drawWeighted r analytic h law hn hm

def targetWeighted : (Q).A → Scale.Support G.family.system n := Prod.snd

def copiesWeighted : (Q).A → Word o.A m := fun a => a.1.2

def extrasWeighted : (Q).A → s.E := fun a => a.1.1

def originalWeighted : Original G Q where
  piece a := s.render r a.1.1 a.1.2 a.2
  positive a := s.actual r hn a.1.1 a.1.2 a.2
  action a z := original_eq G analytic (s.render r a.1.1 a.1.2 a.2).value z

theorem chosenWeighted (a : (Q).A) (z : unitInterval) : (Q).f a z =
    evaluate (s.outer a.1.1).value.val
      ((s.targetWeighted r analytic h law hn hm a).val • (s.d.val •
       ((s.bridge a.1.1).value.val • oldAt o s.d.val a.1.2 z))) := by
  have inside : oldAt o s.d.val a.1.2 z = (r.row a.1.2).act (s.d.val • z) :=
    Subtype.ext (r.row_action a.1.2 (s.d.val • z))
  rw [inside]
  exact (s.originalWeighted r analytic h law hn hm).action a z

def frameWeighted : Frame G o Q s.d (s.targetWeighted r analytic h law hn hm)
    (s.copiesWeighted r analytic h law hn hm) (s.extrasWeighted r analytic h law hn hm) where
  outer e := (s.outer e).value.val
  bridge e := (s.bridge e).value.val
  weak_outer e := G.family.system.scale_le_one (s.outer e).value.property
  weak_bridge e := G.family.system.scale_le_one (s.bridge e).value.property
  action := s.chosenWeighted r analytic h law hn hm

end ThreeSegment
end DistinctPressure.PacketGain

open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => s.drawWeighted r analytic h law hn hm
local notation "U" => s.targetWeighted r analytic h law hn hm
local notation "E" => s.extrasWeighted r analytic h law hn hm
local notation "V" => s.copiesWeighted r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))

theorem jointWeighted : MeasurePreserving T (Q).ν (s.ν.prod (Clock.row o m)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := row_prob o m
  exact (show MeasurePreserving Prod.fst ((s.ν.prod (Clock.row o m)).prod law.law)
    (s.ν.prod (Clock.row o m)) from ⟨measurable_fst,Measure.fst_prod⟩)

theorem prior_rowWeighted : MeasurePreserving V (Q).ν (Clock.row o m) := by
  letI := row_prob o m
  have snd : MeasurePreserving Prod.snd (s.ν.prod (Clock.row o m)) (Clock.row o m) :=
    ⟨measurable_snd,Measure.snd_prod⟩
  exact snd.comp (s.jointWeighted r analytic h law hn hm)

theorem prior_extraWeighted : MeasurePreserving E (Q).ν s.ν := by
  letI := row_prob o m
  have fst : MeasurePreserving Prod.fst (s.ν.prod (Clock.row o m)) s.ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  exact fst.comp (s.jointWeighted r analytic h law hn hm)

theorem factorsWeighted : Factors (Q).ν T U ((Q).prior T) (Scale.law G.family.system n w) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := row_prob o m
  exact sample_factors (s.ν.prod (Clock.row o m)) law.law id law.atom

theorem law_targetWeighted (x : Scale.Support G.family.system n) :
    (Q).ν.real ((U) ⁻¹' {x}) = Scale.law G.family.system n w x :=
  (Q).target_marginal T U (s.factorsWeighted r analytic h law hn hm) x

theorem free_oldWeighted {I : Type*} (v : Word o.A m → I) :
    Separate (Q).paths (symbol E) (symbol (v ∘ V)) := by
  letI := row_prob o m
  exact independent_reads ((s.jointWeighted r analytic h law hn hm).comp (Q).head_map)
    (Dictionary.label id) (Dictionary.label v)

theorem extra_priceWeighted :
    entropy (Q).paths univ (symbol E) (blank _) = Dictionary.price s.ν id := by
  rw [symbol_price]
  have p := s.prior_extraWeighted r analytic h law hn hm
  have e := read_entropy p.measurable (Q).ν (Dictionary.label id) (blank _)
  rw [p.map_eq] at e
  exact e

end ThreeSegment
end DistinctPressure.PacketGain
end

/-! Continuity of the entropy of a fixed finite reading, including arbitrary zero masses. This will be used separately at each finite row length, never on a stationary infinite product. -/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace DistinctPressure.CollisionSum

variable {X G C V Z : Type*} [Fintype X] {p : X → ℝ} {k : ℕ}

def bucket (v : X → V) (y : V) (p : X → ℝ) :=
  ∑ x ∈ univ.filter (fun x => v x = y), p x

theorem bucket_formula (v : X → V) (p : X → ℝ) :
    entropy p v =
      -(∑ y ∈ univ.image v, bucket v y p * Real.log (bucket v y p)) / Real.log 2 := by
  have cover : ∀ x ∈ (univ : Finset X), v x ∈ univ.image v :=
    fun x hx => mem_image_of_mem _ hx
  unfold entropy
  rw [← sum_fiberwise_of_maps_to cover]
  congr 2
  apply sum_congr rfl
  intro y _
  unfold bucket
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  have eq := (mem_filter.mp hx).2
  unfold mass
  rw [eq]

theorem continuous_entropy (v : X → V) : Continuous (fun p => entropy p v) := by
  simp_rw [bucket_formula]
  apply Continuous.div_const
  apply Continuous.neg
  apply continuous_finset_sum
  intro y _
  have b : Continuous (bucket v y) := by
    unfold bucket
    exact continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact Real.continuous_mul_log.comp b

theorem continuous_conditional (c : X → C) (v : X → V) :
    Continuous (fun p => conditional p c v) :=
  (continuous_entropy (fun x => (c x,v x))).sub (continuous_entropy c)

omit [Fintype X] in
theorem continuous_joint (q : G → ℝ) (k : ℕ) :
    Continuous (fun p : X → ℝ => PacketGain.productMass q (wordLaw p k)) := by
  refine continuous_pi fun a => ?_
  exact continuous_const.mul
    (continuous_finset_prod _ (fun i _ => continuous_apply (a.2 i)))

def soften (p : X → ℝ) (t : ℝ) (x : X) := (1-t)*p x + t / Fintype.card X

theorem soften_zero (p : X → ℝ) : Tendsto (soften p) (𝓝[>] 0) (𝓝 p) := by
  have c : Continuous (soften p) := by
    unfold soften
    fun_prop
  have eq : soften p 0 = p := by ext; simp [soften]
  simpa only [eq] using (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

theorem soften_positive [Nonempty X] (hp : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ x, 0 < soften p t x) ∧ ∑ x, soften p t x = 1 := by
  have card : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (zero_lt_one : (0:ℝ) < 1)] with t pos small
  change 0 < t at pos
  change t < 1 at small
  refine ⟨fun x => add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr small.le) (hp x)) (by positivity),?_⟩
  unfold soften
  rw [sum_add_distrib,← mul_sum,sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

end DistinctPressure.CollisionSum
end

/-! The same component, middle and linear-depth readings as for the reusable packet, now on the independent product with arbitrary target weights. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => s.drawWeighted r analytic h law hn hm
local notation "U" => s.targetWeighted r analytic h law hn hm
local notation "E" => s.extrasWeighted r analytic h law hn hm
local notation "V" => s.copiesWeighted r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))

def packetLabelWeighted (c : ℕ) := threeLabel G analytic o Q s.d U V E c

def middleChecksWeighted (c J : ℕ) (θ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  ∀ j < J, Middle Q U (symbol (front G analytic s.d n c ∘ U)) (symbol E)
    (symbol (oldTag o s.d.val n c ∘ V)) θ j

def rowChecksWeighted (θ ζ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b ≤ (((G.family.system.letters.card : ℝ)^2*8)^n)⁻¹ ∧
    ∀ x : ℝ, n ≤ x → (Q).ProbedLayer U T
      ((G.family.system.letters.card:ℝ)^n) b θ ζ 6 x

theorem inverseWeighted (short : ∀ (e : s.E) (v : Word o.A m) (x : Scale.Support G.family.system n),
        ((s.render r e v x).length:ℝ) * symbolCost G ≤ ((n^2:ℕ):ℝ)) :
    (Q).Inverse (n^2) := by
  refine inverse_word (G := G) ?_
  intro a
  let p := s.render r a.1.1 a.1.2 a.2
  exact ⟨p.length,p.value,(s.originalWeighted r analytic h law hn hm).action a,short _ _ _⟩

end ThreeSegment
end DistinctPressure.PacketGain
end

/-! Conditional independence and geometric witnesses of the front, middle and old records for an arbitrary target law. The slot identities are unchanged. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}
variable {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]
variable [NeZero s] {n : ℕ} {o : Source K} (r : Original G o)
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) (A L M : Z → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Weights n w) (hn : 0 < n) (hm : 0 < m)

local notation "S" => three ν a B A L M
local notation "Q" => ThreeSegment.drawWeighted S r analytic h law hn hm
local notation "U" => ThreeSegment.targetWeighted S r analytic h law hn hm
local notation "R" => ThreeSegment.copiesWeighted S r analytic h law hn hm
local notation "Y" => ThreeSegment.extrasWeighted S r analytic h law hn hm
local notation "O" => ThreeSegment.originalWeighted S r analytic h law hn hm
local notation "Z₀" => fun x : Source.A Q => Prod.snd (Y x)
local notation "J₀" => fun x : Source.A Q => Prod.fst (Y x)
open Dictionary Cells

theorem fresh_frontWeighted :
    Route.Uniform (Q).ν (fun u => ((J₀) u).1) (fun u => ((),U u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  exact ((((fair₁ s).left ν).left (Clock.row o m)).left law.law).map
    (fun u => ((),u.2))

theorem fresh_middleWeighted (p : Z → X) :
    Route.Uniform (Q).ν (fun u => ((J₀) u).2.1) (fun u => (p ((Z₀) u),(Z₀) u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  exact ((((fair₂ s).left ν).left (Clock.row o m)).left law.law).map
    (fun u => (p u.1.1.2,u.1.1.2))

theorem fresh_oldWeighted :
    Route.Uniform (Q).ν (fun u => ((J₀) u).2.2) (fun u => ((),R u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  exact ((((fair₃ s).left ν).left (Clock.row o m)).left law.law).map
    (fun u => ((),u.1.2))

theorem fresh_targetWeighted :
    Separate (Q).ν (label U) ((label Y).pair (label R)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  apply flip
  exact independent_reads
    (show MeasurePreserving id (Q).ν (((S).ν.prod (Clock.row o m)).prod law.law)
      from MeasurePreserving.id _)
    ((label (Prod.fst : (S).E × Word o.A m → (S).E)).pair (label Prod.snd))
    (label id)

theorem fresh_rowWeighted : Separate (Q).ν (label R) (label Y) := by
  letI := Route.row_prob o m
  apply flip
  exact independent_reads ((S).jointWeighted r analytic h law hn hm) (label id) (label id)

end CutOverlaps.History.Cylinder

open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}
variable {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]
variable [NeZero s] {n : ℕ} {o : Source K} (r : Original G o)
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) (A L M : Z → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Weights n w) (hn : 0 < n) (hm : 0 < m)

local notation "S" => three ν a B A L M
local notation "Q" => ThreeSegment.drawWeighted S r analytic h law hn hm
local notation "U" => ThreeSegment.targetWeighted S r analytic h law hn hm
local notation "R" => ThreeSegment.copiesWeighted S r analytic h law hn hm
local notation "Y" => ThreeSegment.extrasWeighted S r analytic h law hn hm
local notation "O" => ThreeSegment.originalWeighted S r analytic h law hn hm
local notation "Z₀" => fun x : Source.A Q => Prod.snd (Y x)
local notation "J₀" => fun x : Source.A Q => Prod.fst (Y x)
open Cells Dictionary

theorem shown_frontWeighted :
    Shown O a B (fun u => ((J₀) u).1) (fun _ => ()) U
      (fun _ x => ⟨n,x⟩) ((label Y).pair (label R)) := by
  intro u v same
  have e : Y v = Y u := same.1
  have copy : R v = R u := same.2
  have left := first_slot r ν a B A L M (Y v) (R v) (U v)
  have right := first_slot r ν a B A L M (Y u) (R u) (U u)
  change ∃ T T' S', Split ((S).render r (Y v) (R v) (U v)) T
    (strip a (B (Y u).1.1) ⟨n,U v⟩) S' ∧
    Split ((S).render r (Y u) (R u) (U u)) T' (strip a (B (Y u).1.1) ⟨n,U u⟩) S'
  rw [e,copy] at left ⊢
  exact ⟨_,_,_,left,right⟩

theorem shown_middleWeighted (p : Z → X) :
    Shown O a B (fun u => ((J₀) u).2.1) (fun u => p ((Z₀) u)) Z₀
      (fun t => M ∘ clip p t) ((label (outside p ∘ Y)).pair (label R)) := by
  intro u v same
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same.1
  obtain ⟨marks,aux⟩ := Prod.mk.inj eq
  have copy : R v = R u := same.2
  have left := middle_slot r ν a B A L M (Y v) (R v) (U v)
  have right := middle_slot r ν a B A L M (Y u) (R u) (U u)
  have suffix : strip a (B (Y v).1.2.2) (r.row (R v)) =
      strip a (B (Y u).1.2.2) (r.row (R u)) := by rw [marks,copy]
  rw [suffix,marks] at left
  change ∃ T T' S', Split ((O).piece v) T
    (strip a (B (Y u).1.2.1) (M (clip p (p (Y u).2) (Y v).2))) S' ∧
    Split ((O).piece u) T'
      (strip a (B (Y u).1.2.1) (M (clip p (p (Y u).2) (Y u).2))) S'
  rw [clips aux,clips rfl]
  exact ⟨_,_,_,left,right⟩

theorem shown_oldWeighted (p : Z → X) :
    Shown O a B (fun u => ((J₀) u).2.2) (fun _ => ()) R
      (fun _ => r.row) (label (outside p ∘ Y)) := by
  intro u v same
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same
  have left := old_slot r ν a B A L M (Y v) (R v) (U v)
  have right := old_slot r ν a B A L M (Y u) (R u) (U u)
  rw [(Prod.mk.inj eq).1] at left
  exact ⟨_,_,_,left,right⟩

end CutOverlaps.History.Cylinder
end

/-! The collision estimate extends to nonnegative weights by continuity at each fixed row. The report and the guards are held fixed during the approximation. -/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace DistinctPressure.CollisionSum

variable {X G C V Z : Type*} [Fintype X] {p : X → ℝ} {k : ℕ}

open Real PacketGain

theorem weighted_row [Nonempty X] [Fintype C] [Fintype V] [Nonempty V] [Fintype G]
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (c : X → C) (v : X → V) (z : G → Row X k → Z) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ x y, (∀ i, c (y i) = c (x i)) →
      collision q z x y ≤ a ^ hamming (fun i => v (x i)) (fun i => v (y i))) :
    k * conditional p c v ≤
      conditional (productMass q (wordLaw p k)) (fun a => (a.1,fun i => c (a.2 i)))
        (fun a => z a.1 a.2) +
        k * (log (1 + ((Fintype.card V : ℝ) - 1) * a) / log 2) := by
  let coarse := fun x : Row X k => fun i => c (x i)
  let price := k * (log (1 + ((Fintype.card V : ℝ) - 1) * a) / log 2)
  let read := fun a : G × Row X k => (a.1,coarse a.2)
  let report := fun a : G × Row X k => z a.1 a.2
  have source := ((continuous_conditional c v).tendsto p).comp (soften_zero p)
  have view := (continuous_joint q k).tendsto p |>.comp (soften_zero p)
  have income := (continuous_conditional read report).tendsto _ |>.comp view
  refine le_of_tendsto_of_tendsto (source.const_mul (k:ℝ)) (income.add_const price) ?_
  filter_upwards [soften_positive hp hp1] with t tpos
  have pay := row_entropy tpos.1 tpos.2 hq hq1 c v z ha hc
  rw [← reported_eq _ _ (wordLaw_pos tpos.1 k) coarse z] at pay
  exact pay

end DistinctPressure.CollisionSum
end

/-! The fixed point and distortion estimates hold for every target law, including laws supported on a proper subset. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c e : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (link : I → Piece G) (front : Y → Piece G) (J : Γ → Piece G)
    {o : Source K} (r : Original G o) {R B R₀ E : ℕ}

local notation "N₀" => PacketGain.Stage.packet ρ γ ξ f g d marks link front J t j
variable {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.drawWeighted N₀ r analytic invar law hn hm
local notation "O" => ThreeSegment.originalWeighted N₀ r analytic invar law hn hm

theorem packet_shapeWeighted (i : Tickets s) (u : Clock.Dial t j × I) (z : Y × Γ)
    (v : Word o.A m) (x : Scale.Support G.family.system n) :
    (O).piece (((i,u,z),v),x) =
      (before f g d marks link i u x).join
        (((front z.1).join (J z.2)).join (tailPiece d marks r (i.2.2,v))) := by
  change (ThreeSegment.render N₀ r (i,u,z) v x) = _
  simp only [PacketGain.Stage.packet,Cylinder.three,ThreeSegment.render,
    Cylinder.outer,Cylinder.strip,PacketGain.Stage.middle,before,tailPiece,Piece.join_assoc]

theorem realize_packetWeighted (core : Batch D n k a c (ρ.prod γ) (fun z => (front z.1).join (J z.2)))
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (link i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*R₀ ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (fee : toll D ≤ n) (rest : c ≤ n) :
    Realization D O n k C a := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := ThreeSegment.row_prob o m
  let P := fun (i : Tickets s) (u : Clock.Dial t j × I) (_ : Word o.A m) x => before f g d marks link i u
    (x : Scale.Support G.family.system n)
  let F := fun (i : Tickets s) (_ : Clock.Dial t j × I) (v : Word o.A m)
    (_ : Scale.Support G.family.system n) => tailPiece d marks r (i.2.2,v)
  have first_fee i u v x : charge D (P i u v x) ≤ E*n :=
    outer.charge fee _ ((before_length f g d marks link early late cut fixed bridge i u x).trans
      (Nat.mul_le_mul_right _ first))
  have last_fee i u v x : charge D (F i u v x) ≤ E*n :=
    outer.charge fee _ (tail_length d marks r (i.2.2,v) cut fixed short copies last)
  have ok := core.middle (ν := ticket s) (μ := (Clock.dialLaw t j).prod ξ)
    (ρ := Clock.row o m) (τ := law.law) P F (O).piece
    (packet_shapeWeighted ρ γ ξ f g d marks link front J r analytic invar law hn hm)
    first_fee last_fee
  apply Batch.realize (r := O) ok
  have up : 2*(E:ℝ)+2 ≤ C := by exact_mod_cast bound
  linarith only [fee,rest,mul_le_mul_of_nonneg_right up (Nat.cast_nonneg n)]

end CutOverlaps.History.Tail

open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {h₀ C : ℕ}
open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (link : I → Piece G) (front : Y → Piece G) (J : Γ → Piece G)
    {o : Source K} (r : Original G o) {R B R₀ E : ℕ}

local notation "N₀" => PacketGain.Stage.packet ρ γ ξ f g d marks link front J t j
variable {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.drawWeighted N₀ r analytic invar law hn hm
local notation "O" => ThreeSegment.originalWeighted N₀ r analytic invar law hn hm

theorem packet_profileWeighted (pos : 0 ≤ δ) (core : Good D h₀ δ (k*n) n n (ρ.prod γ) (fun z => (front z.1).join (J z.2)))
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (link i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*R₀ ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (fee : toll D ≤ n) :
    Good D h₀ δ (k*n) (C*n) (C*n) (Q).ν (O).piece := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := ThreeSegment.row_prob o m
  let P := fun (i : Tickets s) (u : Clock.Dial t j × I) (_ : Word o.A m) x => before f g d marks link i u
    (x : Scale.Support G.family.system n)
  let F := fun (i : Tickets s) (_ : Clock.Dial t j × I) (v : Word o.A m)
    (_ : Scale.Support G.family.system n) => tailPiece d marks r (i.2.2,v)
  have first_fee i u v x : Tail.charge D (P i u v x) ≤ ((E*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact outer.charge fee _ ((before_length f g d marks link early late cut fixed bridge i u x).trans
      (Nat.mul_le_mul_right _ first))
  have last_fee i u v x : Tail.charge D (F i u v x) ≤ ((E*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact outer.charge fee _ (tail_length d marks r (i.2.2,v) cut fixed short copies last)
  have ok := core.middle (ν := ticket s) (μ := (Clock.dialLaw t j).prod ξ)
    (ρ := Clock.row o m) (τ := law.law) pos P F (O).piece
    (packet_shapeWeighted ρ γ ξ f g d marks link front J r analytic invar law hn hm)
    first_fee last_fee
  have cap := Nat.mul_le_mul_right n bound
  rw [Nat.add_mul,Nat.mul_assoc] at cap
  exact ok.weaken pos (by omega) (by omega)

end CutOverlaps.History.Profile
end
