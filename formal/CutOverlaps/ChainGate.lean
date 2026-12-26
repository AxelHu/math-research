import CutOverlaps.GateGrowthReal
import CutOverlaps.HistoryTrialSizes

/-! Only a simultaneous affine coordinate obstructs the two logarithmic derivative tests. Projective systems without such a coordinate are allowed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical ENNReal
namespace CutOverlaps.History.Switch

open Cells Phase Tail Probe Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {ε ζ a : ℝ} {N M J : ℕ}
    {D : Distortion.Data G.map Line.segment}

def AffineChart (G : Generators σ) : Prop :=
  ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H unitInterval ∧ (∀ x ∈ unitInterval, deriv H x ≠ 0) ∧
    ∀ i, ∃ c b : ℝ, ∀ x ∈ unitInterval, H (G.map i x) = c * H x + b

open Line Line.Swap in
theorem gate (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (na : ¬ AffineChart G) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) : Gate.Available G := by
  have sys := Markers.interval G analytic
  let i := Classical.arbitrary σ
  obtain ⟨x,hx,fixed⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (sys.analytic i).continuousOn zero_le_one (sys.forward i)
  obtain ⟨q⟩ := sys.linearizer i hx fixed.eq
  obtain ⟨d⟩ := sys.word_data
  by_cases flat : ∀ j, ∀ t ∈ Line.segment, twist q.h (G.map j) t = twist q.h (G.map j) x
  · exfalso
    refine na ⟨q.h,q.analytic,q.regular,?_⟩
    intro j
    obtain ⟨c,h⟩ := uniform_slope (coordinate q) (Line.Swap.letter sys j) (sys.forward j) hx (flat j)
    refine ⟨c,q.h (G.map j 0) - c*q.h 0,?_⟩
    intro t ht
    linarith only [q.differences (sys.forward j) (sys.analytic j) h t ht]
  obtain ⟨j,diff⟩ := not_forall.mp flat
  obtain ⟨p⟩ := construct sys d hx fixed.eq q j diff moves
  obtain ⟨_,ready⟩ := GateGrowth.ready p d live pre
  exact GateGrowth.available ready

end CutOverlaps.History.Switch
end

/-! Read the actual map, not the production record. At a fixed public label, one point of the image already separates records. The exponent uses the supremum derivative norm. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical ENNReal
namespace CutOverlaps.History.Switch

open Cells Phase Tail Probe Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {ε ζ a : ℝ} {N M J : ℕ}
    {D : Distortion.Data G.map Line.segment}

variable {Γ E : Type} [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

theorem identity_cost (U : Piece G) :
    U.cost = -Pressure.bits (derivativeNorm U.value.val) := by
  have eq : LipEnd.scale U.value.val = derivativeNorm U.value.val :=
    Extends.scale_eq (g := U.value.val) U.extends_word
  rw [←eq]
  rfl

theorem map_price (μ : Measure Γ) [IsProbabilityMeasure μ] (U : Γ → Piece G) (idx : Γ → E)
    (apart : Cylinder.DisjointClass U idx) :
    entropy μ univ (Dictionary.label id) (Dictionary.label idx) ≤
      entropy μ univ (Dictionary.label (fun x => (U x).act)) (Dictionary.label idx) := by
  let A := Dictionary.label (fun x => (U x).act)
  let R := Dictionary.label idx
  let X := Dictionary.label (id : Γ → Γ)
  have read : (R.pair A).refines X := by
    intro x y hy
    have e : idx y = idx x := hy.1
    have h : (U y).act = (U x).act := hy.2
    exact apart y x e 0 0 (congrFun h 0)
  have cost := observe_cost μ X R (blank _) A
  rw [Cells.pair_comm R (blank Γ),pair_unit,Dictionary.Shared.known μ read,zero_add] at cost
  exact cost

omit [Fintype Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] in
theorem scale_bound (U : Γ → Piece G) (W C : ℝ)
    (low : ∀ x, W ≤ (U x).cost) (high : ∀ x, (U x).cost ≤ W+C) :
    ∀ x, |(-Pressure.bits (derivativeNorm (U x).value.val))-W| ≤ C := by
  intro x
  rw [←identity_cost,abs_of_nonneg (sub_nonneg.mpr (low x))]
  linarith only [high x]

theorem period_bits (n : ℕ) : period n = ((2:ℝ)^n)⁻¹ := by
  rw [period,Components.tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]

theorem digit_bits (n : ℕ) (x : ℝ) : digit n 0 x = ⌊(2:ℝ)^n*x⌋ := by
  rw [digit,add_zero,period_bits,div_inv_eq_mul,mul_comm]

theorem scalar_grid (n : ℕ) (f : Γ → ℝ) :
    scalar n f = Dictionary.label (fun x => ⌊(2:ℝ)^n*f x⌋) := by
  apply Cells.ext
  intro x
  ext y
  change ((fun _ : Unit => digit n 0 (f y)) = fun _ => digit n 0 (f x)) ↔
    ⌊(2:ℝ)^n*f y⌋ = ⌊(2:ℝ)^n*f x⌋
  simp only [funext_iff,digit_bits,forall_const]

end CutOverlaps.History.Switch
end

/-! A finite random product and its two auxiliary labels. All statistics are on the actual action on the interval. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical ENNReal
namespace CutOverlaps.History.Switch

open Cells Phase Tail Probe Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {ε ζ a : ℝ} {N M J : ℕ}
    {D : Distortion.Data G.map Line.segment}

structure Experiment (G : Generators σ) where
  Γ : Type
  E : Type
  A : Type
  records : Fintype Γ
  measurable : MeasurableSpace Γ
  singletons : MeasurableSingletonClass Γ
  labels : Fintype E
  details : Fintype A
  μ : Measure Γ
  prob : IsProbabilityMeasure μ
  word : Γ → Piece G
  index : Γ → E
  extra : Γ → A

attribute [instance] Experiment.records Experiment.measurable Experiment.singletons
    Experiment.labels Experiment.details Experiment.prob

namespace Experiment

variable (r : Experiment G)

def information :=
  entropy r.μ univ (Dictionary.label (fun i => (r.word i).act)) (Dictionary.label r.index)

def derivative (N : ℕ) (y : unitInterval) :=
  entropy r.μ univ (Dictionary.label (fun i =>
    ⌊(2:ℝ)^N * (Real.log |deriv (r.word i).wordFun y| / Real.log 2)⌋))
    (Dictionary.label r.extra)

structure Meets (r : Experiment G) (N C : ℕ) (D ε ζ cost : ℝ) : Prop where
  scale : ∀ i, |(-Pressure.bits (derivativeNorm (r.word i).value.val)) - (C:ℝ)*N| ≤ cost
  disjoint : Cylinder.DisjointClass r.word r.index
  price : D*C*N-ζ*N ≤ r.information
  refinement : ∀ i j, r.extra i = r.extra j → r.index i = r.index j
  rich : ∀ y : unitInterval, (1-ε)*N ≤ r.derivative N y
  tight : ∀ i, ∃ z : ℝ, ∀ j, r.extra j = r.extra i →
    ∀ y, ((r.word j).act y : ℝ) ∈ Set.Icc z (z+((2:ℝ)^(2*N))⁻¹)

theorem interval (close : ∀ i j, r.extra j = r.extra i → ∀ x y,
    dist ((r.word i).act x) ((r.word j).act y) ≤ period (2*N)) (i : r.Γ) :
    ∃ z : ℝ, ∀ j, r.extra j = r.extra i →
      ∀ y, ((r.word j).act y : ℝ) ∈ Set.Icc z (z+((2:ℝ)^(2*N))⁻¹) := by
  let H := {x : ℝ | ∃ j, r.extra j = r.extra i ∧ ∃ y, ((r.word j).act y : ℝ) = x}
  have live : H.Nonempty := ⟨_,i,rfl,0,rfl⟩
  have low : BddBelow H := by
    refine ⟨0,?_⟩
    rintro z ⟨j,_,y,rfl⟩
    exact ((r.word j).act y).property.1
  refine ⟨sInf H,fun j hj y => ⟨csInf_le low ⟨j,hj,y,rfl⟩,?_⟩⟩
  rw [←sub_le_iff_le_add]
  apply le_csInf live
  rintro z ⟨k,hk,x,rfl⟩
  have near := close j k (hk.trans hj.symm) y x
  rw [Subtype.dist_eq,Real.dist_eq,period_bits] at near
  linarith only [(abs_le.mp near).2]

end Experiment

end CutOverlaps.History.Switch
end

/-! Group the restarted letters, exposing the public index first and both end words second. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical ENNReal
namespace CutOverlaps.History.Switch

open Cells Phase Tail Probe Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {ε ζ a : ℝ} {N M J : ℕ}
    {D : Distortion.Data G.map Line.segment}

open Gate

variable (r : Tail.Draw G) (L : Bool → Piece G) (T : Fin J → Piece G) [NeZero J]

def experiment (M : ℕ) : Experiment G where
  Γ := Records r M J
  E := Index M J
  A := Index M J × Gate.Ends r M
  records := inferInstance
  measurable := inferInstance
  singletons := inferInstance
  labels := inferInstance
  details := inferInstance
  μ := law r M J
  prob := inferInstance
  word := Gate.word r (link L T) M
  index := idx r M J
  extra := fun u => (u.1,u.2.1)

theorem certificate {B d : ℝ} {C : ℕ}
    (p : 0 < M) (deep : ∀ i, ((2*N:ℕ):ℝ) ≤ (r.piece i).cost)
    (room : (d-a)*C ≤ ζ)
    (small : Gate.Small (law r M J) (Gate.word r (link L T) M) (idx r M J)
      (seen r M J) N ((C:ℝ)*N) B a ε) :
    (experiment r L T M).Meets N C d ε ζ B := by
  refine ⟨scale_bound _ _ _ small.low small.high,small.apart,
    le_trans ?_ (le_trans small.price (map_price (law r M J) _ _ small.apart)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg N)]
  · intro i j h
    change (i.1,i.2.1) = (j.1,j.2.1) at h
    exact (Prod.mk.inj h).1
  · intro y
    have rich := small.rich y
    rw [scalar_grid] at rich
    simp only [radial,Real.norm_eq_abs] at rich
    exact rich
  apply Experiment.interval
  exact close r (link L T) M p deep

end CutOverlaps.History.Switch
end

/-! The original gate quantifiers. Choose the integer C using ε alone. A prescribed entropy loss ζ then fixes the separated law and a uniform additive cost for all sufficiently large N. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical ENNReal
namespace CutOverlaps.History.Switch

open Cells Phase Tail Probe Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {ε ζ a : ℝ} {N M J : ℕ}
    {D : Distortion.Data G.map Line.segment}

theorem change_of_scale (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x) (na : ¬ AffineChart G)
    (compact : IsCompact K) (live : K.Nonempty) (pre : G.family.system.Preimages K)
    (hd : 0 < (dimH K).toReal) (pe : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ ζ : ℝ, 0 < ζ → ∃ B : ℝ, ∀ᶠ N : ℕ in atTop,
      ∃ r : Experiment G, r.Meets N C (dimH K).toReal ε ζ B := by
  let d := (dimH K).toReal
  obtain ⟨D⟩ := (Markers.interval G analytic).word_data
  obtain ⟨err,he,M,hm,available⟩ := gate analytic moves na live pre (d/2) ε (half_pos hd) pe
  let C := 6*M*1
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C,pc,?_⟩
  intro ζ pz
  obtain ⟨a,high,below,room⟩ := Trial.choose_rate hd pz C pc
  obtain ⟨p,_⟩ := Tail.alphabet D compact live pre (Or.inr below)
  obtain ⟨J,ready,L,T,gains⟩ :=
    ((Profile.ready p analytic (half_pos hd).le high).and available).exists
  letI : NeZero J := ⟨(show 0 < J from ready.positive).ne'⟩
  obtain ⟨b,link⟩ := Trial.link_bound D L T
  refine ⟨Gate.overhead p 1 M b,?_⟩
  filter_upwards [eventually_ge_atTop J,Gate.precise D M,gains] with N hn acc gain
  have ok := Gate.small p analytic L T ready he.le link hm (n := N) (L₀ := 1) (η := ε)
    (by simpa using hn) (by rw [one_mul]; exact acc) (by rw [one_mul]; exact gain)
  rw [one_mul] at ok
  refine ⟨_, certificate (p.restart N (2*1)) L T hm ?_ room ok⟩
  intro i
  simpa only [mul_one,Nat.cast_mul,Nat.cast_ofNat] using (p.restart_cost N (2*1) i).1

end CutOverlaps.History.Switch
end
