import CutOverlaps.ChainTargets
import CutOverlaps.HistoryStageReuseReady
import CutOverlaps.HistoryStageThree

/-! Testing a complete product of old, middle and independent target records. The report entropy budget uses the size, not the smallest mass, of the finite support. -/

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
open Cells Dictionary
variable {c : ℕ}

theorem test_frontWeighted (room : c + G.family.system.letters.card ≤ E) (size : n+a.length ≤ b*n) :
    Test O a B n b E (fun u => ((J₀) u).1) (fun _ => ()) U
      (fun _ x => ⟨n,x⟩) (fun _ => front G analytic a.value n c)
      (label (front G analytic a.value n c ∘ U)) ((label Y).pair (label R)) := by
  refine ⟨fresh_frontWeighted r ν a B A L M analytic h law hn hm,?_,fun _ _ _ e => e.symm,
    fun _ _ => size,fun _ _ _ near => front_edge G analytic a room near,
    shown_frontWeighted r ν a B A L M analytic h law hn hm⟩
  intro u v same
  have eq : Y v = Y u := same.1
  exact ⟨congrArg (fun x => x.1.1) eq,rfl⟩

theorem test_middleWeighted (p : Z → X) (sure : ClassStable a M p (E*n))
    (size : ∀ z, ((M z).join a).length ≤ b*n) :
    Test O a B n b E (fun u => ((J₀) u).2.1) (fun u => p ((Z₀) u)) Z₀
      (fun t => M ∘ clip p t) (clip p) (label Y)
      ((label (outside p ∘ Y)).pair (label R)) := by
  refine ⟨fresh_middleWeighted r ν a B A L M analytic h law hn hm p,?_,?_,fun _ _ => size _,
    sure.restrict,shown_middleWeighted r ν a B A L M analytic h law hn hm p⟩
  · intro u v same
    have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same.1
    obtain ⟨marks,aux⟩ := Prod.mk.inj eq
    exact ⟨congrArg (fun j => j.2.1) marks,aux⟩
  intro u v same e
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same.1
  obtain ⟨marks,aux⟩ := Prod.mk.inj eq
  change clip p (p (Y u).2) (Y u).2 = clip p (p (Y u).2) (Y v).2 at e
  rw [clips aux,clips rfl] at e
  exact Prod.ext marks e.symm

theorem test_oldWeighted (p : Z → X)
    (room : c*n + Fintype.card o.A*m ≤ E*n)
    (size : ∀ v : Word o.A m, ((r.row v).join a).length ≤ b*n) :
    Test O a B n b E (fun u => ((J₀) u).2.2) (fun _ => ()) R
      (fun _ => r.row) (fun _ => oldTag o a.value.val n c)
      (label (oldTag o a.value.val n c ∘ R)) (label (outside p ∘ Y)) := by
  refine ⟨fresh_oldWeighted r ν a B A L M analytic h law hn hm,?_,fun _ _ _ e => e.symm,
    fun _ => size,fun _ _ _ near => old_edge r a room near,
    shown_oldWeighted r ν a B A L M analytic h law hn hm p⟩
  intro u v same
  have eq : ((Y v).1,p (Y v).2) = ((Y u).1,p (Y u).2) := same
  exact ⟨congrArg (fun j => j.2.2) (Prod.mk.inj eq).1,rfl⟩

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
open Dictionary

theorem three_rightWeighted [Fintype X] [Nonempty X] {c : ℕ} {α : ℝ}
    (p : Z → X)
    (window : Window a B n b E H F)
    (first : c + G.family.system.letters.card ≤ E)
    (last : c*n + Fintype.card o.A*m ≤ E*n)
    (size : n+a.length ≤ b*n)
    (middle : ∀ z, ((M z).join a).length ≤ b*n)
    (old : ∀ v : Word o.A m, ((r.row v).join a).length ≤ b*n)
    (sure : ClassStable a M p (E*n))
    (short : ∀ u, ((O).piece u).length ≤ H*n)
    (paid : count (Tickets s) + count X + (letterCost G*n + count Z + count o.A*m) / s +
      3 * feeStamp n ≤ α*n)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n)) :
    Clock.FromRight Q (threeLabel G analytic o Q a.value U R Y c) P (α*l*n) := by
  have h₁ := (test_frontWeighted r ν a B A L M analytic h law hn hm first size).run
    window (NeZero.pos _) short P report
  have h₂ := (test_middleWeighted r ν a B A L M analytic h law hn hm p sure middle).run
    window (NeZero.pos _) short P report
  have h₃ := (test_oldWeighted r ν a B A L M analytic h law hn hm p last old).run
    window (NeZero.pos _) short P report
  refine count_three (q := Q) U Y R (front G analytic a.value n c ∘ U)
    (oldTag o a.value.val n c ∘ R) (outside p ∘ Y)
    (fun _ _ e => congrArg (outside p) e)
    (fun _ _ e => congrArg (front G analytic a.value n c) e)
    (fun _ _ e => congrArg (oldTag o a.value.val n c) e)
    (fresh_targetWeighted r ν a B A L M analytic h law hn hm)
    (fresh_rowWeighted r ν a B A L M analytic h law hn hm) ?_ P h₁ h₂ h₃
  have pub := (Route.choices (Q).ν (outside p ∘ Y)).trans_eq (count_prod (Tickets s) X)
  have z : Dictionary.price (Q).ν Z₀ ≤ count Z := Route.choices (Q).ν _
  have all := div_le_div_of_nonneg_right
    (add_le_add (add_le_add (price_target Q U) z) (price_word Q o R)) (Nat.cast_nonneg s)
  simp only [add_div] at all paid
  linarith only [pub,all,paid]

end CutOverlaps.History.Cylinder
end

/-! The one-level estimate for a finite target with arbitrary zero atoms. Only a finite collision inequality is passed to the limit. The stationary path measure and the target component partitions stay fixed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Angles

variable {A G X C V : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] (g : A → G) (u : A → X)
    {q : G → ℝ} {p : X → ℝ} {k : ℕ}

variable [Fintype G] [Fintype X]

theorem table_joint (law : Factors ν g u q p)
    (c : (Fin k → X) → C) (z : (Fin k → G) → (Fin k → X) → V) :
    entropy (Line.independent ν) univ (readTable g u (fun a => z a.1 a.2))
      (readTable g u (fun a => (a.1,c a.2))) =
      CollisionSum.conditional (productMass (CollisionSum.wordLaw q k) (CollisionSum.wordLaw p k))
        (fun a => (a.1,c a.2)) (fun a => z a.1 a.2) := by
  let R : Table G X k → _ := fun a => (a.1,c a.2)
  let H : Table G X k → _ := fun a => z a.1 a.2
  have join : (readTable g u R).pair (readTable g u H) =
      readTable g u (fun a => (R a,H a)) := by
    apply Cells.ext
    intro x
    ext y
    exact (Prod.mk.injEq _ _ _ _).to_iff.symm
  rw [CollisionSum.conditional]
  change _ = CollisionSum.entropy _ (fun a => (R a,H a)) - CollisionSum.entropy _ R
  rw [← table_price ν g u law,← table_price ν g u law,← join,
    Dictionary.Shared.chain,pair_unit,add_sub_cancel_left]

end DistinctPressure.PacketGain

open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source
open CollisionSum (wordLaw guardWitness Row)

variable {G : Type} {X : Type*} {V : Type} [Fintype G] [Fintype X] [MetricSpace X]
    (g : q.A → G) (u : q.A → X) {k l r : ℕ} {R x ζ ε C b : ℝ} {p : X → ℝ}

private theorem length_bound {x ε : ℝ} (large : 2 ≤ x) (small : ε < 1/2)
    {l : ℕ} (extra : (l:ℝ) ≤ ε/10*⌈x^2⌉₊) :
    ((⌈x^2⌉₊+l:ℕ):ℝ) ≤ (1+ε/10)*⌈x^2⌉₊ ∧ ((⌈x^2⌉₊+l:ℕ):ℝ) ≤ x^3 := by
  rw [Nat.cast_add,add_mul,one_mul]
  refine ⟨add_le_add le_rfl extra,?_⟩
  have sl := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg ⌈x^2⌉₊ : (0:ℝ) ≤ _)
  have floor := Nat.ceil_lt_add_one (sq_nonneg x)
  have sq : 4 ≤ x^2 := by nlinarith only [large]
  have room' := mul_le_mul_of_nonneg_left large (sq_nonneg x)
  linarith only [extra,sl,floor,sq,room']

variable [Nonempty X]

theorem weighted_step (law : Factors q.ν g u (q.prior g) p)
    (hp : ∀ a, 0 ≤ p a) (sum : ∑ a, p a = 1)
    (pos : 0 < R) (card : (Fintype.card X:ℝ) ≤ R)
    (sensitive : q.Sensitive g u) (inv : q.Inverse r) (per : (r:ℝ) ≤ x^2)
    (hb : 0 ≤ b) (cap : b ≤ 1) (hC : 0 ≤ C)
    (he : 0 < ε) (he' : ε < 1/2) (hz : 0 < ζ)
    (small : ζ < 1/20) (fits : 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ))
    (layer : q.Layer g u R b ε ζ C x) :
    Scale.score p R (2*x) - Scale.score p R x ≤
      (1+ε)*Scale.span q.track ζ x + 2*(C+4*three)/x^2 +
        CollisionSum.penalty X (2*b) * (Scale.count X R (2*x) - Scale.count X R x) := by
  obtain ⟨l,extra,V,z,witness,test⟩ := layer
  obtain ⟨length,many⟩ := length_bound fits.1 he' extra
  let k := ⌈x^2⌉₊
  have width : x^2 ≤ (k:ℝ) := Nat.le_ceil _
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) fits.1
  have hpos : 0 ≤ 2*b := by positivity
  have earn : 0 ≤ C+4*three := add_nonneg hC (mul_nonneg (by norm_num) three_nonneg)
  have hd := Scale.span_nonneg q.track_mono hz hx.le
  have bound := q.row_bound (q.coarse_known g u k R x)
    (q.coarse_diameter g u sensitive k pos card x) inv per many small fits
  have seen := (test.trans (add_le_add bound le_rfl)).trans_eq (show
    (k+l:ℕ) * Scale.span q.track ζ x + 4*three + C =
    (k+l:ℕ) * Scale.span q.track ζ x + (C+4*three) by ring)
  have ht := Scale.adjusted_price he he' hx earn width hd length seen
  have nn : ∀ t, 0 ≤ wordLaw (q.prior g) k t :=
    fun _ => Finset.prod_nonneg (fun _ _ => measureReal_nonneg)
  have hs := CollisionSum.weighted_row hp sum nn (q.guard_total g k)
    (Scale.part R x) (Scale.part R (2*x)) z hpos
    (fun a d same => CollisionSum.collision_of_guardWitness nn hb cap (witness a d same))
  rw [← table_joint q.ν g u law (fun a i => Scale.part R x (a i)) z] at hs
  apply Scale.price_step p pos hx.le (by positivity) (CollisionSum.penalty_nonneg hpos)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) width)
  rw [mul_add (k:ℝ) (_ + _)]
  exact hs.trans (add_le_add_left ht _)

end Source
end DistinctPressure.PacketGain
end

/-! Conditional suffix independence and the common observation at each fixed packet. -/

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
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.drawWeighted N r analytic h law hn hm
local notation "U" => ThreeSegment.targetWeighted N r analytic h law hn hm
local notation "R" => ThreeSegment.copiesWeighted N r analytic h law hn hm
local notation "E" => ThreeSegment.extrasWeighted N r analytic h law hn hm
local notation "W" => (symbol U)
local notation "P" => (symbol (shown ∘ E))

def freshMiddleWeighted :
    Probe.Fresh (Q).paths ((W).pair P) γ (tailLaw d marks r Q m) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := ThreeSegment.row_prob o m
  exact (Q).cut_fresh
    (exposed := fun a => (U a,shown (E a)))
    (gate := fun a => (E a).2.2.2) (laterPart := fun a => ((E a).1.2.2,R a))
    (recut_law s ((Clock.dialLaw t j).prod ξ) ρ γ (law.law) (Clock.row o m))
    (tailAct d marks r) (tail_meas d marks r m) _ (by
      intro x y same
      exact ⟨congrArg Prod.fst same.symm,congrArg Prod.snd same.symm⟩)

theorem sample_middleWeighted (w₀ : Path (Q).A) :
    (freshMiddleWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm (t := t) (j := j)).sample w₀ =
      ((E (w₀ 0)).2.2.2,tailAct d marks r (((E (w₀ 0)).1.2.2,R (w₀ 0)),(Q).seed (shift 1 w₀))) :=
  rfl

local notation "DRAW" => freshMiddleWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm
    (t := t) (j := j)
local notation "PUB" => (shown ∘ E)

theorem point_middleWeighted (x : Path (Q).A) :
    let e := PUB (x 0)
    let a := (DRAW).sample x
    (Q).seed x = (fore f g d marks e).act
      ((candidate d marks L H e (U (x 0))).act ((J a.1).act a.2)) := by
  exact ((N).originalWeighted r analytic h law hn hm).point x

theorem forecast_middleWeighted (x : Path (Q).A) :
    let e := PUB (x 0)
    let a := (DRAW).sample x
    let u := candidate d marks L H e (U (x 0))
    (Q).output x = (fore f g d marks e).wordFun (u.wordFun ((J a.1).wordFun a.2)) := by
  intro e a u
  rw [(J a.1).word_eq,u.word_eq,(fore f g d marks e).word_eq]
  exact congrArg Subtype.val (point_middleWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm x)

open Phase Probe

theorem forecast_distanceWeighted (x y : Path (Q).A) (e : Shown s t j I Y)
    (hx : PUB (x 0) = e) (hy : PUB (y 0) = e)
    {v b : ℝ} (same : y ∈ ((Q).atScale v).atPoint x)
    (budget : (2:ℝ)^((fore f g d marks e).length * symbolCost G) *
      period (PacketGain.precision v) < b) :
    dist (prediction d marks L H J e (U (x 0)) ((DRAW).sample x))
      (prediction d marks L H J e (U (y 0)) ((DRAW).sample y)) < b := by
  let guess (w₀ : Path (Q).A) := (candidate d marks L H e (U (w₀ 0))).act
    ((J ((DRAW).sample w₀).1).act ((DRAW).sample w₀).2)
  have point (w₀ : Path (Q).A) (known : PUB (w₀ 0) = e) :
      (Q).seed w₀ = (fore f g d marks e).act (guess w₀) := by
    unfold guess
    rw [← known]
    exact point_middleWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm w₀
  have close := (Q).seed_close same
  rw [point x hx,point y hy] at close
  have cmp := Piece.seen close budget
  unfold prediction
  rw [Piece.word_eq,Piece.word_eq,Piece.word_eq,Piece.word_eq]
  exact cmp

theorem reads_publicWeighted (B D : Cells (Path (Q).A)) (v : ℝ) :
    ((base B (symbol E) D).pair ((Q).atScale v)).refines P := by
  intro x y same
  exact congrArg shown (show E (y 0) = E (x 0) from same.1.2.1)

end Stage
end DistinctPressure.PacketGain
end

/-! Assemble the two independent ends without a lower bound on any atom. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] [NeZero J] [Nonempty Y] [Nonempty Γ]
    (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : Bool → Piece G) (T : Fin J → Piece G) (front : Y → Piece G) (gate : Γ → Piece G)
    {o : Source K} (r : Original G o)

local notation "N₀" => PacketGain.Stage.packet ρ γ (selector J) f g d marks (Gate.link L T) front gate t j
variable {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.drawWeighted N₀ r analytic invar law hn hm
local notation "O" => ThreeSegment.originalWeighted N₀ r analytic invar law hn hm

def stage_cutWeighted : Cut O L T := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := ThreeSegment.row_prob o m
  refine {
    X := (Fin s × Clock.Dial t j) × Scale.Support G.family.system n
    μ := ((Cylinder.coin s).prod (Clock.dialLaw t j)).prod (law.law)
    Z := (Fin s × Fin s) × (Y × Γ) × Word o.A m
    ν := ((Cylinder.coin s).prod (Cylinder.coin s)).prod ((ρ.prod γ).prod (Clock.row o m))
    first := fun a => (Clock.dial G f g t j a.1.2).join
      (d.join ((marks a.1.1).join ((Piece.mk n a.2).join d)))
    last := fun z => d.join ((marks z.1.1).join
      (((front z.2.1.1).join (gate z.2.1.2)).join (tailPiece d marks r (z.1.2,z.2.2))))
    put := {
      toFun := fun a => ((((a.1.1.1.1,a.2.1),(a.1.1.1.2,a.1.2),a.2.2.1),a.2.2.2),a.1.1.2)
      invFun := fun u => ((((u.1.1.1.1,u.1.1.2.1.1),u.2),u.1.1.2.1.2),
        u.1.1.1.2,u.1.1.2.2,u.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    weight := ?_
    shape := ?_ }
  · rintro ⟨⟨i,a⟩,x⟩ uv ⟨⟨b,c⟩,z,v⟩
    change ((((ticket s).prod (((Clock.dialLaw t j).prod (selector J)).prod
      (ρ.prod γ))).prod (Clock.row o m)).prod (law.law)).real
      {((((i,b,c),(a,uv),z),v),x)} = _
    simp only [ticket,prod_weight]
    ring
  rintro ⟨⟨i,a⟩,x⟩ uv ⟨⟨b,c⟩,z,v⟩
  change (O).piece ((((i,b,c),(a,uv),z),v),x) = _
  rw [packet_shapeWeighted]
  simp only [before,Piece.join_assoc]

end CutOverlaps.History.Macro

open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] [NeZero J] [Nonempty Y] [Nonempty Γ]
    (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : Bool → Piece G) (T : Fin J → Piece G) (front : Y → Piece G) (gate : Γ → Piece G)
    {o : Source K} (r : Original G o)

local notation "N₀" => PacketGain.Stage.packet ρ γ (selector J) f g d marks (Gate.link L T) front gate t j
variable {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.drawWeighted N₀ r analytic invar law hn hm
local notation "O" => ThreeSegment.originalWeighted N₀ r analytic invar law hn hm

variable {B R R₀ E C F : ℕ} {η : ℝ}

set_option maxHeartbeats 700000 in
theorem actualWeighted (active : 0 < M) (pos : 0 ≤ δ) (err : 0 ≤ ε)
    (core : Profile.Good D J δ (k*n) n n (ρ.prod γ) (fun z => (front z.1).join (gate z.2)))
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (Gate.link L T i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*R₀ ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (fee : toll D ≤ n)
    (small : C ≤ k) (rate : 12*C*δ ≤ ε*k) (long : 1 ≤ F) (wide : 4*δ ≤ ε*F)
    (precise : ∀ N ≥ n, Gate.Precise D M N)
    (gain : ∀ N ≥ n, Gate.Gain L T M N δ ε η) :
    Supply O (k*n) F (10*M) (20*M) η := by
  have shape := stage_cutWeighted ρ γ f g d marks L T front gate r (t := t) (j := j)
    analytic invar law hn hm
  have h := Profile.packet_profileWeighted ρ γ (selector J) f g d marks (Gate.link L T)
    front gate r analytic invar law hn hm pos core early late cut fixed bridge short
    copies first last outer bound fee
  have hk : 0 < k := by omega
  have width := Nat.le_mul_of_pos_left n hk
  have turn : 12*((C*n:ℕ):ℝ)*δ ≤ ε*((k*n:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n)]
  exact shape.supply active pos err h (Nat.mul_pos hk hn) (Nat.mul_le_mul_right n small)
    turn long wide (fun N le => precise N (width.trans le)) (fun N le => gain N (width.trans le))

end CutOverlaps.History.Macro

open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Assembly
open Cells Phase Tail
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {J M B₀ L₀ R E C F n m : ℕ} {a δ ε η θ β : ℝ}
    {D : Distortion.Data G.map Line.segment}
    (p : Sep D a) (L : Bool → Piece G) (T : Fin J → Piece G)

variable [NeZero J] {s t j B A : ℕ} [NeZero s] {b : ℝ}
    (f g : σ) (d : Piece G) (marks : Fin s → Piece G)
    {o : Source K} (r : Original G o) {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Weights n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "ρ" => Tail.Draw.ν (main p n B₀)
local notation "γ" => sideLaw p n L₀ M J
local notation "H₁" => front p n B₀
local notation "U" => side p L T n L₀ M
local notation "S" => Stage.packet ρ γ (Macro.selector J) f g d marks (Gate.link L T) H₁ U t j
local notation "Q" => ThreeSegment.drawWeighted S r analytic invar law hn hm
local notation "O" => ThreeSegment.originalWeighted S r analytic invar law hn hm
local notation "K₀" => size B₀ M L₀

variable {H : ℕ}

set_option maxHeartbeats 900000 in
theorem inputsWeighted (stage : Prepared p L T B₀ L₀ M n δ ε η b)
    (active : 0 < M) (pos : 0 ≤ δ) (err : 0 ≤ ε)
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (Gate.link L T i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ A) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*A ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (small : C ≤ K₀) (rate : 12*C*δ ≤ ε*K₀)
    (long : 1 ≤ F) (wide : 4*δ ≤ ε*F)
    (lists : ∀ {q : Source K} (o : Original G q),
      Realization D o n K₀ C a → Uniform G q n H C R θ β) :
    Realization D O n K₀ C a ∧ Uniform G Q n H C R θ β ∧
      Macro.Supply O (K₀*n) F (10*M) (20*M) η := by
  have body := realize_packetWeighted ρ γ (Macro.selector J) f g d marks (Gate.link L T)
    H₁ U r analytic invar law hn hm stage.joint early late cut fixed bridge short copies
    first last outer bound stage.fee le_rfl
  exact ⟨body,lists O body,Macro.actualWeighted ρ γ f g d marks L T H₁ U r analytic invar law hn hm
    active pos err stage.profile early late cut fixed bridge short copies first last outer
    bound stage.fee small rate long wide stage.precise stage.gain⟩

end CutOverlaps.History.Assembly
end

/-! Holding the markers fixed for arbitrary target weights and every linear old-word schedule. -/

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

variable {k : ℕ → ℕ} {δ : ℝ} {o : Source K}

def ThreeTestsWeighted (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (a : Piece G) (B : Fin s → Piece G) [NeZero s]
    (n c b J H F : ℕ) (C δ : ℝ) : Prop :=
  ∀ {Z X : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] [Fintype X] [Nonempty X]
    (ν : Measure Z) [IsProbabilityMeasure ν] (A L M : Z → Piece G) (p : Z → X),
    count X ≤ δ/4*n → count Z ≤ C*n →
    n+a.length ≤ b*n → (∀ z, ((M z).join a).length ≤ b*n) → DisjointClass M p →
    ∀ {m : ℕ}, m ≤ J*n → (∀ v : Word o.A m, ((r.row v).join a).length ≤ b*n) →
    ∀ (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
      (law : G.family.system.Weights n w) (hn : 0 < n) (hm : 0 < m),
      let S := three ν a B A L M
      let q := S.drawWeighted r analytic h law hn hm
      let u := S.targetWeighted r analytic h law hn hm
      let v := S.copiesWeighted r analytic h law hn hm
      let y := S.extrasWeighted r analytic h law hn hm
      let orig := S.originalWeighted r analytic h law hn hm
      (∀ u, (orig.piece u).length ≤ H*n) →
      ∀ {l : ℕ} {V : Type} (P : Word q.A l → V),
        Clock.report q P (F*l*n) →
        Clock.FromRight q (threeLabel G analytic o q a.value u v y c) P (δ*l*n)

theorem reuse_selectionWeighted (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (moves : ¬ ∃ x ∈ seg, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (i : σ)
    (growth : ∃ p : ℕ, ∀ᶠ m in atTop, m ≤ p*k m)
    (pos : 0 < δ) (C : ℝ) (J : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ [NeZero s], ∀ c b : ℕ,
      ∀ᶠ ℓ : ℕ in atTop, ∃ B : Fin s → Scale.Support G.family.system (ℓ+1),
        Function.Injective B ∧ ∀ H : ℕ, ∃ F : ℕ, ∀ᶠ n : ℕ in atTop,
          ThreeTestsWeighted r analytic (anchor G i (k n)) (fun j => ⟨ℓ+1,B j⟩) n c b J H F C δ := by
  have quarter : 0 < δ/4 := by positivity
  filter_upwards [many quarter (letterCost G + C + count o.A*J)] with s pay
  intro inst c b
  obtain ⟨D,full⟩ := disjoint_scale G b
  let E := max D (max (c+G.family.system.letters.card) (c+Fintype.card o.A*J))
  have lo : c+G.family.system.letters.card ≤ E :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hi : c+Fintype.card o.A*J ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [markers G analytic moves np i growth s b E] with ℓ ready
  obtain ⟨B,inj,ok⟩ := ready
  refine ⟨B,inj,?_⟩
  intro H
  obtain ⟨F,test⟩ := ok H
  refine ⟨F,?_⟩
  filter_upwards [test,full E (le_max_left _ _),negligible quarter (count (Tickets s)),
    stamp_small (show 0 < δ/12 by positivity)] with n trials stable fixed tags
  obtain ⟨trial⟩ := trials
  intro Z X _ _ _ _ _ _ ν _ A L M p small large size middle dis m cnt old h w law hn hm
    S q u v y orig short l V P report
  refine three_rightWeighted r ν _ _ A L M analytic h law hn hm p trial lo (old_room hi cnt)
    size middle old (stable _ M p middle dis) short ?_ P report
  have limit : (letterCost G*n + count Z + count o.A*m) / s ≤ δ/4*n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right pay.2 (Nat.cast_nonneg n))
    rw [div_mul_eq_mul_div]
    have past := mul_le_mul_of_nonneg_left
      (show (m:ℝ) ≤ J*(n:ℝ) by exact_mod_cast cnt) (count_positive o.A)
    exact div_le_div_of_nonneg_right (by linarith only [large,past]) (Nat.cast_nonneg _)
  linarith only [fixed,small,limit,tags]

end CutOverlaps.History.Cylinder
end

/-! The fixed-depth middle test at the actual law, regardless of the number of zero atoms. -/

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
local notation "W" => (symbol U)
local notation "P" => (symbol (shown ∘ E))

local notation "DRAW" => freshMiddleWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm
    (t := t) (j := j)
local notation "PUB" => (shown ∘ E)

local notation "Tᵤ" => Scale.Support G.family.system n
local notation "GIVEN" => (symbol (front G analytic (Piece.value d) n c ∘ U))
local notation "CODE" => (fun w₁ : Path (Source.A Q) => U (w₁ 0))
local notation "PIECES" => (fun w₁ : Path (Source.A Q) =>
  candidate d marks L H (PUB (w₁ 0)))

local notation "OUT" => Shown s t j I Y
local notation "PUBLAW" => Measure.prod (coin s)
  (Measure.prod (coin s) (Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) ρ))

variable {ε θ : ℝ} {lo hi N₀ V B₀ R₀ i : ℕ} {C L₀ b : ℝ} {label : Cells Γ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

theorem close_groupWeighted (x y z : Path (Q).A)
    (hy : y ∈ ((GIVEN).pair P).atPoint x) (hz : z ∈ ((GIVEN).pair P).atPoint x)
    (i : unitInterval) :
    dist (((PIECES x) (CODE y)).act i) (((PIECES x) (CODE z)).act i) ≤ period (c*n) := by
  have ay : front G analytic d.value n c (CODE y) = front G analytic d.value n c (CODE x) := hy.1
  have az : front G analytic d.value n c (CODE z) = front G analytic d.value n c (CODE x) := hz.1
  exact candidate_near d marks L H (PUB (x 0)) analytic (ay.trans az.symm) i

theorem observe_groupWeighted {v b : ℝ} (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (budget : (2:ℝ)^(((4*n:ℕ):ℝ) * symbolCost G) * period (PacketGain.precision v) < b)
    (x y z : Path (Q).A) (hy : y ∈ (P).atPoint x) (hz : z ∈ (P).atPoint x)
    (known : z ∈ (symbol E).atPoint y) (same : z ∈ ((Q).atScale v).atPoint y) :
    ((DRAW).sample z).1 = ((DRAW).sample y).1 ∧
      dist (Probe.eval ((PIECES x) (CODE y)) J ((DRAW).sample y))
        (Probe.eval ((PIECES x) (CODE z)) J ((DRAW).sample z)) < b := by
  refine ⟨congrArg (fun e : (N).E => e.2.2.2) (show E (z 0) = E (y 0) from known),?_⟩
  apply forecast_distanceWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm y z
    (PUB (x 0)) hy hz same
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (period_pos _).le) budget
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right ?_
    (generator_cost_nn G))
  exact Nat.cast_le.mpr (fore_length f g d marks _ early late cut fixed)

theorem public_lawWeighted :
    MeasurePreserving (fun w : Path (Q).A => PUB (w 0)) (Q).paths PUBLAW := by
  letI : MeasurableSpace Tᵤ := ⊤
  letI : MeasurableSingletonClass Tᵤ := ⟨fun _ => trivial⟩
  letI := ThreeSegment.row_prob o m
  have mp := (recut_law s ((Clock.dialLaw t j).prod ξ) ρ γ
    (law.law) (Clock.row o m)).comp (Q).head_map
  have fst : MeasurePreserving Prod.fst
      (((law.law).prod PUBLAW).prod (γ.prod ((coin s).prod (Clock.row o m))))
      ((law.law).prod PUBLAW) := ⟨measurable_fst,Measure.fst_prod⟩
  have snd : MeasurePreserving Prod.snd ((law.law).prod PUBLAW) PUBLAW :=
    ⟨measurable_snd,Measure.snd_prod⟩
  exact snd.comp (fst.comp mp)

local notation "CUT" => (Defect.resolution n i)
local notation "OLD" => (symbol (oldTag o (Subtype.val (Piece.value d)) n c ∘ R))
local notation "SCALE" => tolerance (Nat.cast ((5+R₀)*n:ℕ) * symbolCost G)
local notation "GUESS" => candidate d marks L H

set_option maxHeartbeats 450000 in
theorem single_middleWeighted
    (big : 2 ≤ C) (large : 2*D.maximum ≤ C)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N₀)
    (bound : Budget D a C L₀ N₀ V B₀ (Fintype.card Tᵤ))
    (rich : ∀ y : unitInterval, (1-a.η)*N₀ ≤
      entropy γ univ (scalar N₀ (fun i => radial (deriv (J i).wordFun y))) label)
    (live : 0 ≤ L₀) (rate : (2:ℝ)^L₀ ≤ C)
    (lists : ShortTails (tailLaw d marks r Q m) Subtype.val N₀ B₀ a.β)
    (start : V+N₀ ≤ lo) (order : lo ≤ hi)
    (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n)
    (short : ∀ y, (H y).length ≤ R₀*n)
    (small : 4*period (c*n) ≤ SCALE) (narrow : period (c*n) ≤ SCALE*period lo)
    (paid : (2*Fintype.card Tᵤ)*C*b ≤ SCALE*period hi*period N₀)
    (budget : (2:ℝ)^(((4*n:ℕ):ℝ) * symbolCost G) *
      period (PacketGain.precision (CUT/2)) < b)
    (bad : Set OUT) (rare : (PUBLAW).real bad ≤ 1/(Fintype.card Tᵤ:ℝ))
    (res : ∀ e ∉ bad, ∀ y z : Tᵤ,
      dist ((GUESS e y).act 0) ((GUESS e z).act 0) ≤ period hi →
      ∀ t : unitInterval, dist (evaluate y.val (d.act t)) (evaluate z.val (d.act t)) ≤
        Scale.radius ((G.family.system.letters.card:ℝ)^n) (CUT/8))
    (localize : ∀ e ∉ bad, ∀ y z : Tᵤ, SCALE * mesh Tᵤ hi ≤
      dist ((GUESS e z).act 0) ((GUESS e y).act 0) →
      Localized (GUESS e z).wordFun (GUESS e y).wordFun L₀) :
    letI := targetMetric G analytic d.value n
    Middle Q U GIVEN (symbol E) OLD ε i := by
  letI := targetMetric G analytic d.value n
  have right := reads_publicWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm GIVEN OLD (CUT/2)
  have mp := public_lawWeighted ρ γ ξ f g d marks L H J r analytic h law hn hm (t := t) (j := j)
  have meas : MeasurableSet bad := (Set.toFinite _).measurableSet
  refine Source.middle_geometry D a J Q analytic d U (symbol E) OLD P
    big large short_gate thin bound rich DRAW live rate lists right (mp.measurable meas)
    ((mp.measureReal_preimage meas.nullMeasurableSet).le.trans rare)
    PIECES start order ?_ small narrow paid ?_ ?_ ?_ ?_
  · exact fun _ => candidate_width d marks L H _ cut fixed crossing short _
  · exact fun x y hy z hz => close_groupWeighted (c := c) (t := t) (j := j) ρ γ ξ f g d marks L H J r analytic h law hn hm x y z hy hz
  · exact fun x good => res (PUB (x 0)) good
  · exact fun x good => localize (PUB (x 0)) good
  · exact fun x y hy z hz => observe_groupWeighted (t := t) (j := j) ρ γ ξ f g d marks L H J r analytic h law hn hm
      early late cut fixed budget x y z hy hz

end Stage
end DistinctPressure.PacketGain
end
