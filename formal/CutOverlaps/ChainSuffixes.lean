import CutOverlaps.ChainGrid
import CutOverlaps.ChainProtocols
import CutOverlaps.PacketGainSamplePrepared
import CutOverlaps.PacketGainStageRecover

/-! The rate for a row report is determined by the rendering lengths and the distribution-specific three tests. Length estimates do not use any lower bound for the atom probabilities. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

theorem original_lengthWeighted {β C : ℝ} {H R : ℕ}
    (linear : s.Linear n C) (short : ∀ a, (r.piece a).length ≤ R)
    (copies : (m:ℝ) ≤ β*n) (budget : C + β*R ≤ H)
    (u : (s.drawWeighted r analytic h law hn hm).A) :
    ((s.originalWeighted r analytic h law hn hm).piece u).length ≤ H*n := by
  change (s.render r u.1.1 u.1.2 u.2).length ≤ _
  have old : ((r.row u.1.2).length:ℝ) ≤ (m:ℝ)*R := by
    exact_mod_cast r.row_length short u.1.2
  rw [s.render_length]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [linear u.1.1,old,mul_le_mul_of_nonneg_right copies (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)]

end ThreeSegment

end DistinctPressure.PacketGain

open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace Stage
variable {s : ℕ} [NeZero s] {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (d : Piece G) (marks : Fin s → Piece G) (A L M : Z → Piece G)
    {θ η width C R : ℝ}
local notation "T" => CutOverlaps.History.Cylinder.three ν d marks A L M
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.drawWeighted T r analytic h law hn hm
local notation "LABEL" => ThreeSegment.packetLabelWeighted T r analytic h law hn hm c

variable {X : Type} [Fintype X] [Nonempty X]
    {δ W D : ℝ} {H b F J R₀ l : ℕ} {V : Type}

theorem reportsWeighted (p : Z → X)
    (test : ThreeTestsWeighted r analytic d marks n c b J H F
      (δ/4+(1+letterCost G)*b) δ)
    (small : count X ≤ δ/4*n) (separate : DisjointClass M p)
    (cut : (d.length : ℝ) ≤ D*n)
    (scale : ∀ z, Pressure.loss G.family.system.scale (M z).value.val ≤ W*n)
    (linear : (T).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J*n)
    (head : 1+D ≤ b) (mid : W/(-Pressure.bits G.family.system.hi) + D ≤ b)
    (old : (J:ℝ)*R₀ + D ≤ b) (total : C+(J:ℝ)*R₀ ≤ H)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n)) :
    Clock.FromRight Q LABEL P (δ*l*n) := by
  have size : n+d.length ≤ b*n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [cut,mul_le_mul_of_nonneg_right head (Nat.cast_nonneg n)]
  have middle := middle_short d M scale cut mid
  have many : count Z ≤ (δ/4+(1+letterCost G)*b)*n := class_count d separate middle small
  have cmp : (m:ℝ) ≤ J*(n:ℝ) := by exact_mod_cast copies
  exact test ν A L M p small many size middle separate copies (old_short d r short cmp cut old)
    h law hn hm ((T).original_lengthWeighted r analytic h law hn hm linear short cmp total) P report

end Stage
end DistinctPressure.PacketGain

open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)

local notation "N" => packet ρ γ ξ f g d marks L H J t j
local notation "A₀" => (fun z : Z => Clock.dial G f g t j (Prod.fst (Prod.fst z)))
local notation "L₀" => (fun z : Z => L (Prod.snd (Prod.fst z)))
local notation "M₀" => (middle (C := Clock.Dial t j × I) H J)
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.drawWeighted N r analytic h law hn hm
local notation "LABEL" => ThreeSegment.packetLabelWeighted N r analytic h law hn hm c

variable {X : Type} [Fintype X] [Nonempty X]
    {δ W D C : ℝ} {H₀ b F J₀ R₀ l : ℕ} {V : Type}

theorem recoveredWeighted (idx : Γ → X)
    (test : ThreeTestsWeighted r analytic d marks n c b J₀ H₀ F
      (δ/4+(1+letterCost G)*b) δ)
    (small : count ((Clock.Dial t j × I) × X) ≤ δ/4*n)
    (apart : ∀ y y', ∀ t t', (H y).act t = (H y').act t' → y = y')
    (gate : DisjointClass J idx)
    (cut : (d.length : ℝ) ≤ D*n)
    (scale : ∀ z : Z, Pressure.loss G.family.system.scale (M₀ z).value.val ≤ W*n)
    (linear : (N).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J₀*n)
    (head : 1+D ≤ b) (mid : W/(-Pressure.bits G.family.system.hi) + D ≤ b)
    (old : (J₀:ℝ)*R₀ + D ≤ b) (total : C+(J₀:ℝ)*R₀ ≤ H₀)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n)) :
    Clock.FromRight Q LABEL P (δ*l*n) := by
  exact reportsWeighted ν d marks A₀ L₀ M₀ r analytic h law hn hm (exposed idx)
    test small (disjoint H J idx apart gate) cut scale linear short copies
    head mid old total P report

theorem short_originalWeighted (linear : (N).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J₀*n)
    (total : C+(J₀:ℝ)*R₀ ≤ H₀) (u : (Q).A) :
    n ≤ (((N).originalWeighted r analytic h law hn hm).piece u).length ∧
      (((N).originalWeighted r analytic h law hn hm).piece u).length ≤ H₀*n := by
  have cmp : (m:ℝ) ≤ J₀*(n:ℝ) := by exact_mod_cast copies
  refine ⟨?_,(N).original_lengthWeighted r analytic h law hn hm linear short cmp total u⟩
  change n ≤ ((N).render r u.1.1 u.1.2 u.2).length
  rw [ThreeSegment.render_length]
  omega

end Stage
end DistinctPressure.PacketGain
end

/-! Unshifted packet coordination at every scale, allowing zero target weights. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open scoped Classical ENNReal
namespace CutOverlaps.History.Ordinary
open Cells Phase Components PacketGain
variable {K : Set unitInterval} {q : Source K} {m v n : ℕ} {t u a h ε ζ C d : ℝ}

open Scale

variable {s : ℕ} {r M T : ℝ}

theorem weighted_tail (pos : 0 < d) (cost : 0 ≤ T)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Margins ε s r ζ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {K : Set unitInterval} (q : Source K)
      {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X] {G : Type} [Fintype G]
      (g : q.A → G) (u : q.A → X) (p : X → ℝ) {l : ℕ} {M b : ℝ},
      Power q n d T → 0 < M → (Fintype.card X:ℝ) ≤ M^n →
      (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
      Factors q.ν g u (q.prior g) p →
      q.Sensitive g u → q.Inverse l → l ≤ n^2 →
      0 ≤ b → b ≤ 1 → b ≤ ((M^2*8)^n)⁻¹ →
      (∀ x : ℝ, n ≤ x → q.Layer g u (M^n) b ε ζ C x) →
      ∀ h : ℝ, n ≤ h →
        Cells.entropy q.paths univ (symbol u) (symbol (part (M^n) (2*h) ∘ u)) ≤
          (1+2*ε)*(q.data.information-q.curve (h/2)) + error ε (C+4*three) n := by
  have small := hm.2.2.2.2.2.1
  filter_upwards [change_grid pos cost,Source.eventual_room hm.2.2.2.2.1 small,
    eventually_ge_atTop 1] with n transfer fits hn
  intro K q X _ _ _ G _ g u p l M b power hM card hp hp' law sensitive inv per hb hb' tiny
    layers h hh
  have positive : 0 ≤ C+4*three :=
    add_nonneg hC (mul_nonneg (by norm_num) three_nonneg)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hR := pow_pos hM n
  have hδ := CollisionSum.penalty_nonneg (V := X) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb)
  have mono : Monotone (Scale.score p (M^n)) :=
    fun _ _ le => CollisionSum.entropy_order hp fun _ _ => Scale.part_nested hR le
  have step : Step q.track (Scale.score p (M^n)) (Scale.count X (M^n)) n
      ε ζ (2*(C+4*three)) (CollisionSum.penalty X (2*b)) := by
    intro x hx
    have per' : (l:ℝ) ≤ x^2 :=
      (show (l:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast per).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2)
    exact q.weighted_step g u law hp hp' hR card sensitive inv per' hb hb' hC
      hε hε' hm.2.2.2.2.1 small (fits x hx) (layers x hx)
  have extra := (mul_comm _ _).le.trans
    (CollisionSum.dyadic_budget (X := X) (V := X) hM n hb tiny card card)
  have result := first hn' hε hm (by positivity : 0 ≤ 2*(C+4*three)) hδ q.track_mono
    mono q.track_le (count_lower (M^n)) (count_upper (M^n)) (score_exact p (M^n)) step hh
  have bound := result.trans (add_le_add_right extra _)
  rw [conditional _ _ _ _ (q.target_marginal g u law)]
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have smaller := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*(2*(C+4*three)))
    (by positivity : (0:ℝ) < 3*(n:ℝ)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn.le hh 2) (by norm_num : (0:ℝ) ≤ 3))
  have grid := transfer q power ζ small h hh
  unfold error
  linarith only [bound,smaller,mul_le_mul_of_nonneg_left grid (by positivity : 0 ≤ 1+2*ε)]

open TestGeometry Pressure Pressure.Interval
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}

theorem weighted_packet (pos : 0 < d) (cost : 0 ≤ T)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Scale.Margins ε s r ζ)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K) (o : Source K) (old : Original G o) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {w : LipEnd unitInterval → ℝ}
      (z : ThreeSegment G) (law : G.family.system.Weights n w) (hn : 0 < n) (copies : 0 < m),
      letI := targetMetric G analytic z.d n
      let q := z.drawWeighted old analytic inv law hn copies
      let u := z.targetWeighted old analytic inv law hn copies
      Power q n d T →
      (∀ (e : z.E) (v : Word o.A m) (x : Scale.Support G.family.system n),
        ((z.render old e v x).length:ℝ) * symbolCost G ≤ ((n^2:ℕ):ℝ)) →
      z.rowChecksWeighted old analytic inv law hn copies ε ζ →
      ∀ h : ℝ, n ≤ h →
        Cells.entropy q.paths univ (symbol u) (classes q u (2*h)) ≤
          (1+2*ε)*(q.data.information-q.curve (h/2)) + packetError ε n := by
  filter_upwards [weighted_tail pos cost hε hε' hm (by norm_num : (0:ℝ) ≤ 6)] with n ready
  intro m w z law hn copies
  letI := targetMetric G analytic z.d n
  let q := z.drawWeighted old analytic inv law hn copies
  let u := z.targetWeighted old analytic inv law hn copies
  let g := fun a : q.A => (z.extrasWeighted old analytic inv law hn copies a,
    z.copiesWeighted old analytic inv law hn copies a)
  letI := Scale.support_nonempty G.family.system n
  dsimp only
  intro power short checks
  obtain ⟨b,hb,cap,tiny,rows⟩ := checks
  have hM : (0:ℝ) < G.family.system.letters.card :=
    Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  exact ready q g u _ power hM (Scale.support_card G.family.system n)
    law.nn law.sum (z.factorsWeighted old analytic inv law hn copies)
    ((z.frameWeighted old analytic inv law hn copies).sensitive analytic)
    (z.inverseWeighted old analytic inv law hn copies short) le_rfl hb cap tiny
    (fun x large => q.probed_layer u g (rows x large))

end CutOverlaps.History.Ordinary
end

/-! Use the uniform list and the genuine old word tail in the middle test. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision Angles
namespace Stage

variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)

local notation "N" => packet ρ γ ξ f g d marks L H J t j
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.drawWeighted N r analytic h law hn hm
local notation "U" => ThreeSegment.targetWeighted N r analytic h law hn hm
local notation "R" => ThreeSegment.copiesWeighted N r analytic h law hn hm
local notation "E" => ThreeSegment.extrasWeighted N r analytic h law hn hm

variable {ε θ : ℝ} {N₀ V R₀ J₀ : ℕ} {C : ℝ} {label : Cells Γ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)
open CutOverlaps.History.Tail

set_option maxHeartbeats 550000 in
theorem middle_of_gateWeighted
    (pay : MiddleCost D a n c N₀ V R₀ C)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N₀)
    (rich : ∀ y : unitInterval, (1-a.η)*N₀ ≤
      entropy γ univ (scalar N₀ (fun i => radial (deriv (J i).wordFun y))) label)
    (lists : Lists (tailLaw d marks r Q m) N₀ θ a.β)
    (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n)
    (short : ∀ y, (H y).length ≤ R₀*n)
    (good : ∀ i < J₀, Localization.Located (t := t) (j := j)
      ξ d marks L ρ H n i R₀) :
    (N).middleChecksWeighted r analytic h law hn hm c J₀ ε := by
  obtain ⟨lists⟩ := lists
  intro i hi
  obtain ⟨order,b,budget,paid⟩ := pay.price i
  obtain ⟨bad,rare,good⟩ := good i hi
  have rate : (2:ℝ)^(1:ℝ) ≤ C := by rw [Real.rpow_one]; exact pay.big
  refine single_middleWeighted (t := t) (j := j) (i := i) (c := c) ρ γ ξ f g d marks L H J
    r analytic h law hn hm D a pay.big pay.large short_gate thin pay.bound rich zero_le_one rate
    lists le_rfl order early late cut fixed crossing short pay.small pay.narrow
    paid budget bad rare ?_ ?_
  · exact fun e he y z => (good e he y z).resolve
  exact fun e he y z => (good e he z y).read

end Stage
end DistinctPressure.PacketGain

open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ}

open Phase Probe Decision Angles
namespace Stage
variable {ε θ : ℝ} {L₀ V R₀ N₀ : ℕ} {C : ℝ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

open CutOverlaps.History.Tail

variable {Γ : Type} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ] [Nonempty Γ]
    {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] {label : Cells Γ} {α : ℝ} {J₀ B₀ : ℕ} (p : Sep D α)
    (γ : Measure Γ) [IsProbabilityMeasure γ] (ξ : Measure I) [IsProbabilityMeasure ξ]
    (f g : σ) (d : Piece G) (marks : Fin s → Piece G) (L : I → Piece G) (J : Γ → Piece G)

local notation "Y" => (p.restart n B₀)
local notation "N" => packet (History.Tail.Draw.ν Y) γ ξ f g d marks L (History.Tail.Draw.piece Y) J t j
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.drawWeighted N r analytic h law hn hm
variable {E A B F R : ℕ}

set_option maxHeartbeats 950000 in
theorem actual_middleWeighted
    (pay : MiddleCost D a n c N₀ V (restart_length G B₀) C)
    (good : Stopped D p n J₀ B₀)
    (uniform : History.Tail.Uniform G Q n F E R θ a.β)
    (short : ∀ i, (r.piece i).length ≤ A) (copies : m ≤ B*n)
    (budget : 4+B*A ≤ R) (len : F*n ≤ N₀)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N₀)
    (rich : ∀ y : unitInterval, (1-a.η)*N₀ ≤
      entropy γ univ (scalar N₀ (fun i => radial (deriv (J i).wordFun y))) label)
    (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n) :
    (N).middleChecksWeighted r analytic h law hn hm c J₀ ε := by
  have tails := Uniform.tails d marks r uniform cut fixed short copies budget len
  exact middle_of_gateWeighted (t := t) (j := j) (Y).ν γ ξ f g d marks L (Y).piece J
    r analytic h law hn hm D a pay short_gate thin rich tails early late cut fixed crossing
    good.1 (good.2 s t j I ξ d marks L cut fixed crossing)

end Stage
end DistinctPressure.PacketGain
end

/-! The clock draw is factored by a direct permutation of the new product law. The cardinality bound uses only the original sample types. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)

local notation "N" => packet ρ γ ξ f g d marks L H J t j
local notation "A₀" => (fun z : Z => Clock.dial G f g t j (Prod.fst (Prod.fst z)))
local notation "L₀" => (fun z : Z => L (Prod.snd (Prod.fst z)))
local notation "M₀" => (middle (C := Clock.Dial t j × I) H J)
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.drawWeighted N r analytic h law hn hm
local notation "R" => ThreeSegment.originalWeighted N r analytic h law hn hm

def triple_drawWeighted (t j : ℕ) : Clock.Draw (ThreeSegment.originalWeighted
    (packet ρ γ ξ f g d marks L H J t j) r analytic h law hn hm) f g t j := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := ThreeSegment.row_prob o m
  let S := packet ρ γ ξ f g d marks L H J t j
  let rewire := fun (z : Clock.Dial t j) (x : Tickets s × I × Y × Γ) =>
    (x.1,(z,x.2.1),x.2.2)
  exact {
    X := ((Tickets s × I × Y × Γ) × Word o.A m) × Scale.Support G.family.system n
    μ := (((ticket s).prod (ξ.prod (ρ.prod γ))).prod (Clock.row o m)).prod law.law
    rest := fun x =>
      let bridge := S.bridge (rewire (0,0) x.1.1)
      let old := (r.row x.1.2).join d
      let first := (d.join (marks x.1.1.1.1))
      first.join ((Piece.mk n x.2).join (d.join (bridge.join old)))
    build := fun z x => ((rewire z x.1.1,x.1.2),x.2)
    action := fun _ _ _ => rfl
    law := ((((Extract.first (Clock.dialLaw t j) ξ).left (ρ.prod γ)).right (ticket s)).left
      (Clock.row o m)).left law.law }

end Stage
end DistinctPressure.PacketGain

open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)

local notation "N" => packet ρ γ ξ f g d marks L H J t j
local notation "A₀" => (fun z : Z => Clock.dial G f g t j (Prod.fst (Prod.fst z)))
local notation "L₀" => (fun z : Z => L (Prod.snd (Prod.fst z)))
local notation "M₀" => (middle (C := Clock.Dial t j × I) H J)
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.drawWeighted N r analytic h law hn hm
local notation "R" => ThreeSegment.originalWeighted N r analytic h law hn hm
variable {C : ℝ} {J₀ B₀ : ℕ}

theorem draw_countWeighted
    (fixed : count (Tickets s) ≤ n) (small : count Z ≤ C*n)
    (copies : m ≤ J₀*n)
    (budget : 1+C+count o.A*J₀+letterCost G ≤ B₀) :
    count (Q).A ≤ B₀*n := by
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  change count (((Tickets s × Z) × Word o.A m) × Scale.Support G.family.system n) ≤ _
  rw [count_prod,count_prod,count_prod,count_word]
  have cmp : (m:ℝ) ≤ J₀*(n:ℝ) := by exact_mod_cast copies
  linarith only [fixed,small,mul_le_mul_of_nonneg_left cmp (count_positive o.A),
    count_target G n,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)]

theorem triple_preparedWeighted {δ W D : ℝ} {b R₀ : ℕ}
    {X : Type} [Fintype X] [Nonempty X] (idx : Γ → X)
    (fixed : count (Tickets s) ≤ n)
    (small : count ((Clock.Dial t j × I) × X) ≤ δ/4*n)
    (apart : ∀ y y', ∀ t t', (H y).act t = (H y').act t' → y = y')
    (gate : DisjointClass J idx)
    (cut : (d.length : ℝ) ≤ D*n)
    (scale : ∀ z : Z, Pressure.loss G.family.system.scale (M₀ z).value.val ≤ W*n)
    (linear : (N).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J₀*n)
    (mid : W/(-Pressure.bits G.family.system.hi) + D ≤ b)
    (total : C+(J₀:ℝ)*R₀ ≤ B₀)
    (budget : 1+(δ/4+(1+letterCost G)*b)+count o.A*J₀+letterCost G ≤ B₀) :
    Clock.Prepared G Q f g B₀ n t j := by
  have size := middle_short d M₀ scale cut mid
  have many := class_count d (disjoint H J idx apart gate) size small
  refine ⟨R,⟨triple_drawWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm t j⟩,
    short_originalWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm linear short copies total,?_⟩
  exact (CutOverlaps.History.Route.choices (Q).ν id).trans
    (draw_countWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm fixed many copies budget)

end Stage
end DistinctPressure.PacketGain
end

/-! Factorization after fixing the templates and all outer words holds for nonnegative weights. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open SlotLaw Line CollisionSum
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "Q" => s.drawWeighted r analytic h law hn hm
local notation "U" => s.targetWeighted r analytic h law hn hm
local notation "E" => s.extrasWeighted r analytic h law hn hm
local notation "V" => s.copiesWeighted r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))
local notation "D" => s.E × Word t.T m
local notation "F" => Word S.A (m*o.slots)
local notation "R" => s.E × Word o.A m
local notation "X" => Scale.Support G.family.system n

theorem fill_weightWeighted (z : D) (v : F) :
    (Q).prior T (s.fill (m := m) r t (z,v)) = s.templateWeight r t z * Iid.weight S.ν v := by
  letI := row_prob o m
  have mp := s.jointWeighted r analytic h law hn hm
  have e := mp.measureReal_preimage
    (measurableSet_singleton (s.fill (m := m) r t (z,v))).nullMeasurableSet
  refine e.trans ?_
  change (s.ν.prod (Clock.row o m)).real {(z.1,t.batch m (z.2,v))} = _
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod,t.batch_weight,templateWeight,mul_assoc]

theorem all_guardsWeighted {B : Type} {A : Type} (z : Row R k → Row X k → B)
    (v : X → A) {b : ℝ} {x y : Row X k}
    (each : ∀ d : Row D k, guardWitness (wordLaw (Iid.weight S.ν (n := m*o.slots)) k)
      (fun u => z (fun i => s.fill (m := m) r t (d i,u i))) v b x y) :
    guardWitness (wordLaw ((Q).prior T) k) z v b x y := by
  apply row_guards (s.fill (m := m) r t) (s.fill_weightWeighted r analytic h law hn hm t) _ _ each
  · exact fun _ => mul_nonneg measureReal_nonneg (Finset.prod_nonneg (fun _ _ => t.nonneg _))
  exact s.template_total r t

def slotChecksWeighted (κ θ ζ : ℝ) : Prop :=
  letI := targetMetric G analytic s.d n
  let N := (G.family.system.letters.card:ℝ)^n
  ∀ x : ℝ, n ≤ x →
    let j := ⌈x^2⌉₊
    let coarse := (Q).coarseRow T U j N x
    ∃ l : ℕ, (l:ℝ) ≤ θ/10*j ∧ ∃ (Y : Type) (z : Row R j → Row X j → Y),
      (∀ a d : Row X j, (∀ i, Scale.part N x (d i) = Scale.part N x (a i)) →
        ∀ e : Row D j,
          guardWitness (wordLaw (Iid.weight S.ν (n := m*o.slots)) j)
            (fun u => z (fun i => s.fill (m := m) r t (e i,u i)))
            (Scale.part N (2*x)) (κ^(m*o.slots)) a d) ∧
      Probe.Observes (Q).paths (words (Q).A j) ((Q).actual T U z)
        (((Q).later j l).pair ((Q).atScale ((2+5*ζ)*x))) coarse ((Q).targets U j) (θ/10) 6

theorem slot_rowsWeighted {b : ℕ} {κ θ ζ : ℝ}
    (nonneg : 0 ≤ κ) (weak : κ ≤ 1)
    (rate : κ^b ≤ ((G.family.system.letters.card:ℝ)^2*8)⁻¹)
    (enough : b*n ≤ m*o.slots)
    (test : s.slotChecksWeighted r analytic h law hn hm t κ θ ζ) :
    s.rowChecksWeighted r analytic h law hn hm θ ζ := by
  letI := targetMetric G analytic s.d n
  refine ⟨κ^(m*o.slots),pow_nonneg nonneg _,pow_le_one₀ nonneg weak,?_,?_⟩
  · refine (pow_le_pow_of_le_one nonneg weak enough).trans ?_
    rw [pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) rate _
  intro x large
  obtain ⟨l,short,Y,z,guards,reads⟩ := test x large
  exact ⟨l,short,Y,z,fun a d same => s.all_guardsWeighted r analytic h law hn hm t z _
    (guards a d same),reads⟩

end ThreeSegment

end DistinctPressure.PacketGain
end

/-! Rows of candidates depend on the rendered words on each letter, independently of the probability space used to realize them. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace LongRow
open CollisionSum

variable {q q' : Source K} {X T : Type}
    (r : Original G q) (r' : Original G q')
    (u : T → X → q.A) (u' : T → X → q'.A)

theorem same_array (equal : ∀ i x, r.piece (u i x) = r'.piece (u' i x))
    (e : Row T k) (a : Row X k) :
    array r u e a = array r' u' e a := by
  let w : Word q.A k := fun i => u (e i) (a i)
  let v : Word q'.A k := fun i => u' (e i) (a i)
  suffices h : ∀ l ≤ k, r.path l (MobiusOverlaps.Cuts.extend w) =
      r'.path l (MobiusOverlaps.Cuts.extend v) from h k le_rfl
  intro l hl
  induction l with
  | zero => rfl
  | succ l ih =>
    have hi : l < k := hl
    have left : MobiusOverlaps.Cuts.extend w l = w ⟨l,hi⟩ := by
      simpa [block] using congrFun (read_extend w) ⟨l,hi⟩
    have right : MobiusOverlaps.Cuts.extend v l = v ⟨l,hi⟩ := by
      simpa [block] using congrFun (read_extend v) ⟨l,hi⟩
    rw [Original.path,Original.path,ih hi.le,left,right]
    exact congrArg (Piece.join _) (equal (e ⟨l,hi⟩) (a ⟨l,hi⟩))

theorem same_report (equal : ∀ i x, r.piece (u i x) = r'.piece (u' i x))
    [Fintype X] (k : ℕ) (A b : ℝ) :
    report (k := k) r u A b = report r' u' A b := by
  funext e x
  unfold report
  rw [show array r u e = array r' u' e from funext (same_array r r' u u' equal e)]

end LongRow
end DistinctPressure.PacketGain
end

/-! The guard and report depend only on the deterministic product of words. Evaluate them at the uniform reference weights while keeping the actual observation and its sampling law unchanged. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
open SlotLaw Line CollisionSum
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
variable {S : SlotLaw G} (t : Template S o r)
local notation "Q" => s.drawWeighted r analytic h law hn hm
local notation "U" => s.targetWeighted r analytic h law hn hm
local notation "E" => s.extrasWeighted r analytic h law hn hm
local notation "V" => s.copiesWeighted r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))
local notation "D" => s.E × Word t.T m
local notation "F" => Word S.A (m*o.slots)
local notation "R" => s.E × Word o.A m
local notation "X" => Scale.Support G.family.system n

open LongRow Localization Filter Probe
local notation "O" => ThreeSegment.originalWeighted s r analytic h law hn hm
variable {w₀ : LipEnd unitInterval → ℝ} (refLaw : G.family.system.Target n w₀)
local notation "P" => (G.family.system.letters.card:ℝ)

local notation "O₀" => ThreeSegment.original s r analytic h refLaw hn hm

def putWeighted (e : R) (x : X) : (Q).A := (e,x)

theorem report_equal (k : ℕ) (y : ℝ) :
    report (k := k) O (s.putWeighted r analytic h law hn hm) ((P^n)^k) y =
      s.reportRow (k := k) r analytic h refLaw hn hm y :=
  same_report O O₀ (s.putWeighted r analytic h law hn hm)
    (s.packetLetter r analytic h refLaw hn hm) (fun _ _ => rfl) k _ y

variable {ε θ ζ κ b : ℝ} {L B₀ C₀ J₀ U₀ M W N₀ H₀ V₀ R₀ v : ℕ}
    {chart : Charts b}
    (d : Distortion.Data G.map Line.segment) (acc : Accuracy (ε/10) θ)

set_option maxHeartbeats 750000 in
theorem full_checksWeighted (ext : Extend G b)
    (sch : Schedule chart 0 ((dimH K).toReal/2) P 0 U₀ v B₀)
    (live : 0 < ε) (small : ε ≤ 1) (hz : 0 < ζ) (long : 0 < L)
    (wide : B₀ ≤ (ε/10)/4*W) (cost : (M:ℝ)*L ≤ (ε/10)/2*W) (pos : 0 < W)
    (size : ∀ x : ℝ, n ≤ x →
      Sized chart d acc v W C₀ N₀ V₀ R₀ L n ⌈x^2⌉₊ x ζ)
    (low : ∀ i, W*(n:ℝ) ≤ ((O).piece i).cost)
    (short : ∀ i, ((O).piece i).length ≤ R₀*n)
    (uniform : History.Tail.Uniform G Q n H₀ C₀ J₀ θ acc.β) (early : H₀ ≤ L)
    (gate : History.Macro.Supply O (W*n) N₀ M V₀ acc.η)
    (guard : s.Guarded r analytic h refLaw hn hm t κ ζ) :
    s.slotChecksWeighted r analytic h law hn hm t κ ε ζ := by
  letI := targetMetric G analytic s.d n
  letI := Scale.support_nonempty G.family.system n
  intro x hx
  let put := s.putWeighted r analytic h law hn hm

  obtain ⟨l,bill,seen⟩ := terminal O put T U d acc ext sch
    (by positivity) (by linarith only [small]) hz long wide cost pos
    (fun _ => rfl) ((s.frameWeighted r analytic h law hn hm).sensitive analytic)
    (Scale.support_card _ _) (size x hx) low short uniform early gate
  dsimp only [put] at seen
  rw [s.report_equal r analytic h law hn hm refLaw] at seen
  exact ⟨l,bill,C(unitInterval,ℝ),s.reportRow r analytic h refLaw hn hm ((2+ζ)*x),
    guard x hx,seen⟩

set_option maxHeartbeats 800000 in
theorem slot_check_of_testsWeighted
    (scheme : Scheme G K acc H₀ M W)
    (live : 0 < ε) (small : ε ≤ 1) (hz : 0 < ζ)
    (size : ∀ x : ℝ, n ≤ x →
      Sized scheme.chart d acc scheme.starting W C₀ N₀ V₀
        (LongRow.row_length G W C₀) scheme.scale n ⌈x^2⌉₊ x ζ)
    {α : ℝ} (body : History.Tail.Realization d O n W C₀ α)
    (uniform : History.Tail.Uniform G Q n H₀ C₀ J₀ θ acc.β)
    (gate : History.Macro.Supply O (W*n) N₀ M V₀ acc.η)
    (guard : s.Guarded r analytic h refLaw hn hm t κ ζ) :
    s.slotChecksWeighted r analytic h law hn hm t κ ε ζ :=
  full_checksWeighted s r analytic h law hn hm t refLaw d acc scheme.ext scheme.schedule live small hz
    scheme.order scheme.wide scheme.cost scheme.pos size body.low
    (fun i => length_of_high _ (body.high i)) uniform scheme.early gate guard

end ThreeSegment
end DistinctPressure.PacketGain
end
