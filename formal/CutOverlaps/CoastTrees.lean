import CutOverlaps.CoastReports
import CutOverlaps.CoastShifts
import CutOverlaps.EnclosedLift
import CutOverlaps.HistoryPackInput
import CutOverlaps.HistorySourcePoint
import CutOverlaps.HolomorphicTests
import CutOverlaps.LinePeriodic
import CutOverlaps.PairCurveRealize
import CutOverlaps.PlaneSystem
import CutOverlaps.PositiveDimension
import CutOverlaps.StepIncrements
import CutOverlaps.StepPlanar

/-! Supremum distances on the original comparison domain, with neither enlargement nor extension in the report. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I 𝕜 : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {p : Process A} {f : A → 𝕜 → 𝕜} {U : Set 𝕜} {a : A → Action U}
    {s : Presentation a I} {n N b : ℕ} {C θ : ℝ}
    {F V : Cells (Path A)}

def initial (f : A → 𝕜 → 𝕜) (U : Set 𝕜) (b : ℕ) (F : Cells (Path A)) (δ : ℝ) :=
  ∀ v w, v ∈ F.atPoint w → ∀ z ∈ U, dist (composeMaps f b v z) (composeMaps f b w z) ≤ δ

def separated (f : A → 𝕜 → 𝕜) (U : Set 𝕜) (b : ℕ) (V : Cells (Path A)) (δ : ℝ) :=
  ∀ v w, v ∉ V.atPoint w →
    δ ≤ sSup ((fun z => dist (composeMaps f b v z) (composeMaps f b w z)) '' U)

def Statement (p : Process A) (f : A → 𝕜 → 𝕜) (U : Set 𝕜)
    (Y : Path A → 𝕜) (coord : 𝕜 → I → ℝ) : Prop :=
  ∃ (g : Coding A I) (Z : Observation (Path A) U),
    (∀ x, (Z.value x:𝕜) = Y x) ∧ (∀ x i, g.value x i = coord (Y x) i) ∧
    (∀ j, residue g p j = mean g p j - Information.hiddenRate p Z) ∧
    Tree p g (originalLabel f U) (initial f U) (separated f U)

def acts (a : A → Action U) (f : A → 𝕜 → 𝕜) := ∀ i (z : U), ((a i).map z:𝕜) = f i z

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem products (h : acts a f) (n : ℕ) (w : Path A) (z : U) :
    ((multiply a n w).map z:𝕜) = composeMaps f n w z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [multiply,Action.product_apply,ih,composeMaps,comp_apply,h]

variable [CompactSpace U]

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem accurate_iff (h : acts a f) (nn : 0 ≤ C) :
    Accurate a b F C ↔ initial f U b F C := by
  unfold Accurate initial
  refine forall_congr' fun v => forall_congr' fun w => forall_congr' fun _ => ?_
  rw [Action.sup_le nn]
  constructor
  · intro eq z hz
    rw [←products h b v ⟨z,hz⟩,←products h b w ⟨z,hz⟩]
    exact eq ⟨z,hz⟩
  intro eq z
  have bd := eq z z.property
  rw [←products h b v z,←products h b w z] at bd
  exact bd

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem apart (h : acts a f) (live : U.Nonempty) (sep : separated f U b V C) :
    Apart a b V C := by
  intro v w ne
  apply (sep v w ne).trans
  apply csSup_le (live.image _)
  rintro _ ⟨z,hz,rfl⟩
  dsimp only
  rw [←products h b v ⟨z,hz⟩,←products h b w ⟨z,hz⟩]
  exact Action.at_le (multiply a b v) (multiply a b w) ⟨z,hz⟩

omit [CompactSpace U] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem original_labels (h : acts a f) (b : ℕ) :
    (productLabel a b).refines (originalLabel f U b) := by
  intro w v hv
  apply (Reporting.product_cells f U b v w).mpr
  intro z hz
  rw [←products h b v ⟨z,hz⟩,←products h b w ⟨z,hz⟩,(product_eq _ _ _ _).mp hv]

end CutOverlaps.History.Cube
end

/-! A law of geometric tests at exponent four gives the estimate in the original coordinates. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I 𝕜 : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {p : Process A} {f : A → 𝕜 → 𝕜} {U : Set 𝕜} {a : A → Action U}
    {s : Presentation a I} {n N b : ℕ} {C θ : ℝ}
    {F V : Cells (Path A)}

universe uX
variable [CompactSpace U] {B ι : Type*} [MetricSpace B]
    {Y : Path A → 𝕜} {coord : 𝕜 → I → ℝ}

theorem of_tests (ext : Extension a B) (good : s.coding.Good p.law θ)
    (cuts : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ ε : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (cuts j) k).real (R j)) (pos : 0 < ε)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e : Ends p (CutOverlaps.selected p cuts k R) ε η,
      Phase.Reports.{uX,_,_,_,_} s θ e)
    (act : acts a f) (meas : Measurable s.point)
    (pt : ∀ x, (s.point x:𝕜) = Y x)
    (ev : ∀ x i, s.coding.value x i = coord (Y x) i) :
    Statement p f U Y coord := by
  refine ⟨s.coding,s.observed meas,pt,ev,fun j => residue_formula s meas p j,?_⟩
  have live : U.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  refine estimate ext good cuts k R hδ hm mass pos tests (original_labels act) ?_ ?_
  · exact Eventually.of_forall fun _ _ _ _ => (accurate_iff act (tolerance_pos _).le).mpr
  exact Eventually.of_forall fun _ _ _ _ => apart act live

theorem of_law (ext : Extension a B) (good : s.coding.Good p.law θ)
    (l : Geometric.Law ι p s θ 4) (act : acts a f) (meas : Measurable s.point)
    (pt : ∀ x, (s.point x:𝕜) = Y x)
    (ev : ∀ x i, s.coding.value x i = coord (Y x) i) :
    Statement p f U Y coord :=
  of_tests ext good l.cuts l.k l.events l.positive l.measurable l.mass
    (div_pos l.pos (by norm_num)) l.remote act meas pt ev

end CutOverlaps.History.Cube
end

/-! The dimension deficit is the actual measure dimension deficit, without supplementary entropy assumptions. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I 𝕜 : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {p : Process A} {f : A → 𝕜 → 𝕜} {U : Set 𝕜} {a : A → Action U}
    {s : Presentation a I} {n N b : ℕ} {C θ : ℝ}
    {F V : Cells (Path A)}

theorem ratio (r : Realized f U I) (p : Process A) (hp : p.Positive)
    (compact : IsCompact U) (live : U.Nonempty)
    (inv : ∀ i, MapsTo (f i) U U) (smooth : ∀ i, AnalyticOnNhd 𝕜 (f i) U)
    (bound : ∀ i, ∀ x ∈ U, ‖deriv (f i) x‖ < 1)
    {Y : Path A → 𝕜} (identity : Y = Subtype.val ∘ r.observation.point) :
    Reporting.dimension (p.law.map Y) = r.observation.ratio p := by
  have actual := r.intrinsic p hp compact live inv smooth bound
  have nn : 0 ≤ r.observation.ratio p := div_nonneg actual.2.1 actual.1.le
  rw [identity,Reporting.dimension]
  change (Ball.upperDimension (r.observation.imageLaw p)).toReal = _
  rw [actual.2.2.2.2.1.upper,ENNReal.toReal_ofReal nn]

end CutOverlaps.History.Cube
end

/-! Concrete versions of the plane and axis realizations retaining the coordinate identities. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Geometric
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℂ → ℂ} {U Ω K : Set ℂ}
    {p : Process A} {θ : ℝ}

def planar (z : ℂ) (i : Bool) := cond i z.im z.re
def axial (z : ℂ) (_ : Unit) := z.re
def scalar (x : ℝ) (_ : Unit) := x

theorem plane_reading (compact : IsCompact U) (live : U.Nonempty) (openΩ : IsOpen Ω) (sub : U ⊆ Ω)
    (forward : ∀ a, MapsTo (f a) U (interior U))
    (strict : ∀ a, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist (f a x) (f a y) < dist x y)
    (small : ∀ a, ∀ x ∈ U, ‖deriv (f a) x‖ < 1)
    (inj : ∀ a, InjOn (f a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (f a) Ω) :
    ∃ r : Realized f U Bool, r.core = U ∧ r.outer ⊆ Ω ∧
      ∀ w j, r.observation.coding.value w j = planar (r.observation.point w) j := by
  obtain ⟨J,hJ,r⟩ := complex_enlargement compact openΩ sub forward strict small inj smooth
  letI : CompactSpace U := isCompact_iff_compactSpace.mp compact
  obtain ⟨x,hx⟩ := live
  let s := r.shrinking.plane ⟨x,hx⟩ isometry_subtype_coe
  exact ⟨⟨U,J,Subset.rfl,r,s,fun w => (s.point w).property,r.same⟩,rfl,hJ,fun _ i => by cases i <;> rfl⟩

theorem axis_reading (compact : IsCompact U) (openΩ : IsOpen Ω) (sub : U ⊆ Ω)
    (forward : ∀ a, MapsTo (f a) U (interior U))
    (strict : ∀ a, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist (f a x) (f a y) < dist x y)
    (small : ∀ a, ∀ x ∈ U, ‖deriv (f a) x‖ < 1)
    (inj : ∀ a, InjOn (f a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (f a) Ω)
    {K : Set ℂ} (closed : IsClosed K) (live : K.Nonempty) (inside : K ⊆ U)
    (inv : ∀ a, MapsTo (f a) K K) (real : ∀ x ∈ K, x.im = 0) :
    ∃ r : Realized f U Unit, r.core = U ∧ r.outer ⊆ Ω ∧
      (∀ w, (r.observation.point w).val ∈ K) ∧
      ∀ w j, r.observation.coding.value w j = axial (r.observation.point w) j := by
  obtain ⟨J,hJ,r⟩ := complex_enlargement compact openΩ sub forward strict small inj smooth
  letI : CompactSpace U := isCompact_iff_compactSpace.mp compact
  obtain ⟨x,hx⟩ := live
  let x₀ : U := ⟨x,inside hx⟩
  let W := (Subtype.val : U → ℂ) ⁻¹' K
  have closedW : IsClosed W := closed.preimage continuous_subtype_val
  have liveW : W.Nonempty := ⟨x₀,hx⟩
  have invW (a : A) : MapsTo (r.inner a).map W W := fun _ h => inv a h
  let s := r.shrinking.axis x₀ isometry_subtype_coe closedW liveW invW
    (fun _ h => real _ h)
  exact ⟨⟨U,J,Subset.rfl,r,s,fun w => (s.point w).property,r.same⟩,rfl,hJ,
    r.shrinking.in_closed x₀ closedW liveW invW,fun _ _ => rfl⟩

end CutOverlaps.History.Cube
end

/-! A true action and a two-sided extension on the original interval. Generators may touch the endpoints. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Geometric Grid
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {U : Set ℝ} {J : Set ℂ} {r : Realized f U Unit} {q : Realized g J Unit}
    {p : Process A} {θ : ℝ} {N b : ℕ} {F V : Cells (Path A)}

def direct (r : Realized f U Unit) (inv : ∀ i, MapsTo (f i) U U) (i : A) :
    Action U where
  map := ⟨fun x => ⟨f i x,inv i x.property⟩,
    ((r.system.continuous i).mono (r.contains.trans r.system.sub)).restrict.subtype_mk _⟩
  contracts x y := r.system.weak i (r.system.sub (r.contains x.property))
    (r.system.sub (r.contains y.property))

def outer (r : Realized f U Unit) (inv : ∀ i, MapsTo (f i) U U) :
    Extension (direct r inv) r.outer where
  incl x := r.system.extension.incl ⟨x,r.contains x.property⟩
  isometry := fun _ _ => rfl
  outer := r.system.extension.outer
  agrees := fun _ _ => rfl
  open_at i x := r.system.extension.open_at i ⟨x,r.contains x.property⟩
  inverse := r.system.extension.inverse

def restrictedView (h : Lift.Comparison r q) :
    Presentation (direct r h.forward) Unit where
  coding := h.view.coding
  point x := ⟨r.observation.point x,r.coded x⟩
  step x := Subtype.ext (congrArg (Subtype.val : r.core → ℝ) (r.observation.step x))
  upper := h.view.upper
  lower := h.view.lower

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem direct_acts (r : Realized f U Unit) (inv : ∀ i, MapsTo (f i) U U) :
    acts (direct r inv) f := fun _ _ => rfl

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem gap [CompactSpace U] (r : Realized f U Unit) (inv : ∀ i, MapsTo (f i) U U)
    (b : ℕ) (x y : Path A) :
    dist (multiply (direct r inv) b x) (multiply (direct r inv) b y) ≤
      dist (multiply r.system.inner b x) (multiply r.system.inner b y) := by
  rw [Action.sup_le dist_nonneg]
  intro z
  rw [Subtype.dist_eq,products (direct_acts r inv),products (direct_acts r inv)]
  exact (r.system.close b x y dist_nonneg).mp le_rfl z (r.contains z.property)

end CutOverlaps.History.Cube
end

/-! Binding exponent-four tests to their coded points and coordinates on the actual complex core. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Geometric
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℂ → ℂ} {U Ω K : Set ℂ}
    {p : Process A} {θ : ℝ}

variable {I : Type*} [Fintype I] (r : Realized f U I)
    {o : ℂ}

omit [MeasurableSingletonClass A] [Fintype I] in
theorem point_eq (ho : o ∈ U) :
    codingPoint f o = Subtype.val ∘ r.observation.point := by
  funext w
  apply Tendsto.limUnder_eq
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [r.system.shrinking.uniform pos] with n close
  have near := close w ⟨o,r.contains ho⟩ (r.observation.point (shift n w))
  rw [r.observation.word,Subtype.dist_eq,r.system.value] at near
  exact near

theorem holomorphic (core : r.core = U) (family : RealMultipliers.OpenFamily Ω f)
    (compact : IsCompact U) (ho : o ∈ U) (conn : IsPreconnected U) (sub : U ⊆ Ω)
    (inv : ∀ i, MapsTo (f i) U U) (small : ∀ i, ∀ z ∈ U, ‖deriv (f i) z‖ < 1)
    (p : Process A) (hp : p.Positive)
    (thin : Reporting.dimension (p.law.map (codingPoint f o)) < Fintype.card I)
    (read : Angles.Readout ℂ I) (standard : Distortion.Standard read r.observation)
    (sampling : FiniteAngles p r.observation read) (coord : ℂ → I → ℝ)
    (ev : ∀ w j, r.observation.coding.value w j = coord (r.observation.point w) j) :
    Statement p f U (codingPoint f o) coord := by
  have smooth (i) : AnalyticOnNhd ℂ (f i) U := (family.letter i).hol.mono sub
  have moves : ¬ ∃ z ∈ U, ∀ i, f i z = z := by
    rintro ⟨z,hz,h⟩
    obtain ⟨i,ne⟩ := family.moves z (sub hz)
    exact ne (h i)
  have pt := point_eq r ho
  rw [ratio r p hp compact ⟨o,ho⟩ inv smooth small pt] at thin
  obtain ⟨θ,good⟩ := r.observation.coding.phase p.law
  have tests := r.holomorphic_tests read standard p hp compact ⟨o,ho⟩ r.contains
    (by rw [core]; exact conn) inv smooth small moves thin sampling θ
  obtain ⟨l⟩ := tests 4 (by decide)
  have h : Statement p f r.core (codingPoint f o) coord := by
    refine of_law r.system.extension good l (fun _ _ => rfl) r.observation.on_core ?_ ?_
    · intro w
      rw [pt]
      rfl
    intro w j
    rw [pt]
    exact ev w j
  rwa [core] at h

end CutOverlaps.History.Cube
end

/-! Remote holomorphic tests from reports known only on the original interval. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Geometric Grid
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {U : Set ℝ} {J : Set ℂ} {r : Realized f U Unit} {q : Realized g J Unit}
    {p : Process A} {θ : ℝ} {N b : ℕ} {F V : Cells (Path A)}

variable [CompactSpace U] (h : Lift.Comparison r q)
include h

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem linear_entry (D : ℕ) (positive : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, ∀ F : Cells (Path A),
      Accurate (direct r h.forward) b F (tolerance (magnitude N / 2)) →
      Accurate q.system.inner b F (period (2*(D*N))) := by
  obtain ⟨K,_,lift⟩ := h.toAligned.lift_accuracy
  filter_upwards [eventually_ge_atTop (4*(K*D+1))] with N large
  have hn : 0 < N := by omega
  intro b F acc
  apply lift _ (by positivity) b F
  intro x y eq z hz
  have near := (accurate_iff (direct_acts r h.forward) (tolerance_pos _).le).mp acc x y eq z hz
  refine near.trans (tolerance_anti ?_)
  rw [show K * (2 * (D*N)) = 2 * (K*D*N) by ring, Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Geometric.growth large]

theorem remote {ι : Type*} (l : Geometric.Law ι p q.observation θ 4) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ e : Ends p (CutOverlaps.selected p l.cuts l.k l.events) (l.β/16) η,
      Phase.Reports.{0,_,_,_,_} (restrictedView h) θ e := by
  have positive : 0 < l.D := by
    have hs := l.size
    unfold Geometric.width at hs
    exact Nat.cast_pos.mp (lt_of_lt_of_le
      (add_pos_of_pos_of_nonneg zero_lt_one (bits_nonnegative A)) hs)
  filter_upwards [small_errors] with η small
  intro e
  refine ⟨l.D,l.β,l.pos,?_⟩
  filter_upwards [l.tests,eventually_ge_atTop (4*(l.D+1)),linear_entry h l.D positive]
    with N all large lift
  intro b size F V word _ acc apart
  obtain ⟨u⟩ := all b size (Or.inr rfl)
  have sep : Apart r.system.inner b V (tolerance (magnitude N ^ 4)) :=
    fun x y ne => (apart x y ne).trans (gap r h.forward b x y)
  obtain ⟨v⟩ := h.remote_sample u ⟨l.pos,l.le,le_rfl,small,size,by omega⟩ l.size large
    word (lift b F acc) sep
  exact ⟨⟨v.j,v.a,v.n,v.len,v.size,v.mark,v.measurable,v.charts⟩⟩

end CutOverlaps.History.Cube
end

/-! Both blocked models use the complex comparison neighborhood even when point readings are one-dimensional. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Geometric
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℂ → ℂ} {U Ω K : Set ℂ}
    {p : Process A} {θ : ℝ}

open Angles

theorem plane_tree (family : RealMultipliers.OpenFamily Ω f)
    (compact : IsCompact U) (zeroK : 0 ∈ U) (conn : IsPreconnected U) (inside : U ⊆ Ω)
    (stay : ∀ i, MapsTo (f i) U (interior U))
    (strict : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist (f i x) (f i y) < dist x y)
    (small : ∀ i, ∀ z ∈ U, ‖deriv (f i) z‖ < 1)
    (nr : ¬ RealMultipliers.AllReal Ω f) (na : ¬ HolomorphicOverlaps.AffineIn Ω f)
    (p : Process A) (hp : p.Positive)
    (thin : Reporting.dimension (p.law.map (codingPoint f 0)) < 2) :
    Statement p f U (codingPoint f 0) planar := by
  have live : U.Nonempty := ⟨_,zeroK⟩
  obtain ⟨r,core,_,ev⟩ := plane_reading compact live family.op inside stay strict small
    (fun i => (family.letter i).inj) (fun i => (family.letter i).hol.differentiableOn)
  have inv (i) : MapsTo (f i) U U := fun _ hx => interior_subset (stay i hx)
  obtain ⟨d⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    inv (fun i => (family.letter i).hol.mono inside) small
  have sampling := Plane.angles r p hp d r.coded live family inside nr na
    (fun q sep => q.increments d live p hp sep)
  exact holomorphic r core family compact zeroK conn inside inv small p hp
    (by simpa only [Fintype.card_bool,Nat.cast_ofNat] using thin)
    polar (Distortion.standard_plane _) sampling planar ev

theorem axis_tree (m : Curve.Model Ω f)
    (compact : IsCompact U) (zeroK : 0 ∈ U) (conn : IsPreconnected U) (inside : U ⊆ Ω)
    (stay : ∀ i, MapsTo (f i) U (interior U))
    (strict : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist (f i x) (f i y) < dist x y)
    (small : ∀ i, ∀ z ∈ U, ‖deriv (f i) z‖ < 1)
    (p : Process A) (hp : p.Positive)
    (thin : Reporting.dimension (p.law.map (codingPoint f 0)) < 1) :
    Statement p f U (codingPoint f 0) axial := by
  let Z := U ∩ m.locus
  have origin : (0:ℂ) ∈ Z := ⟨zeroK,m.zero⟩
  have inv (i : A) : MapsTo (f i) Z Z :=
    fun _ hx => ⟨interior_subset (stay i hx.1),m.stable i hx.2⟩
  have sub : Z ⊆ U := inter_subset_left
  have closed : IsCompact Z := m.compact_locus compact inside
  obtain ⟨r,core,_,coded,ev⟩ := axis_reading compact m.family.op inside stay strict small
    (fun i => (m.family.letter i).inj) (fun i => (m.family.letter i).hol.differentiableOn)
    closed.isClosed ⟨_,origin⟩ sub inv (fun x hx => m.real x hx.2)
  obtain ⟨d⟩ := Distortion.analytic r.system closed (sub.trans (r.contains.trans r.system.sub))
    inv (fun i => (m.family.letter i).hol.mono (sub.trans inside))
    (fun i x hx => small i x hx.1)
  have sampling := m.finite_angles d origin inter_subset_right r coded p hp
  exact holomorphic r core m.family compact zeroK conn inside
    (fun i _ hx => interior_subset (stay i hx)) small p hp
    (by simpa only [Fintype.card_unit,Nat.cast_one] using thin)
    (modulus ℂ) (Distortion.standard_line _) sampling axial ev

end CutOverlaps.History.Cube
end

/-! The lifted observations still read the original real coordinate. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Geometric Grid
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {U : Set ℝ} {J : Set ℂ} {r : Realized f U Unit} {q : Realized g J Unit}
    {p : Process A} {θ : ℝ} {N b : ℕ} {F V : Cells (Path A)}

open Lift

theorem compare (e : Lift.Enclosure r) (inter : (interior U).Nonempty) (inv : ∀ a, MapsTo (f a) U U) :
    ∃ (g : A → ℂ → ℂ) (J : Set ℂ) (q : Realized g J Unit), Lift.Comparison r q ∧
      ∀ w j, q.observation.coding.value w j = scalar (r.observation.point w) j := by
  have c := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have live := (inter.mono interior_subset).mono r.contains
  have smooth (a) : AnalyticOnNhd ℝ (f a) r.core :=
    fun x hx => (e.smooth x (r.system.sub hx) a).1
  have bound (a) (x) (hx : x ∈ r.core) := (e.smooth x (r.system.sub hx) a).2
  have invK (a : A) : MapsTo (f a) r.core r.core :=
    fun _ hx => r.system.forward a (r.system.sub hx)
  obtain ⟨g,t⟩ := Lift.trace smooth
  have forward := t.forward invK
  obtain ⟨J,Ω,inside,cJ,vJ,ho,sub,diff,inj,small,shrink,strict⟩ :=
    tube (line_compact c) (line_convex e.inner) forward t.hol (t.derivative bound)
      (t.pairs e.inner smooth bound)
  obtain ⟨q,core,_,_,ev⟩ :=
    axis_reading cJ ho sub strict shrink small inj diff (line_compact c).isClosed
      (line_live live) inside forward (fun x hx => line_real x hx)
  have traceI : Trace f g U := ⟨fun a => (t.hol a).mono (image_mono r.contains),
    fun a _ h => t.eq a _ (r.contains h),fun a _ h => t.slope a _ (r.contains h)⟩
  have inK := inside.trans q.contains
  have cmp : Lift.Comparison r q := by
    refine ⟨⟨traceI,inv,inter,(image_mono r.contains).trans inK,?_,?_⟩,t,inK⟩
    · rw [core]
      exact vJ.isPreconnected
    rw [core]
    exact fun a => ((diff a).analyticOnNhd ho).mono sub
  refine ⟨g,J,q,cmp,?_⟩
  intro w j
  rw [ev,cmp.toAligned.point]
  rfl

end CutOverlaps.History.Cube
end

/-! The real slice needed for information and tree estimates is forced by the blocked system. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Geometric
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℂ → ℂ} {U Ω K : Set ℂ}
    {p : Process A} {θ : ℝ}

open RealMultipliers

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem real_model (family : OpenFamily Ω f) (bounded : Bornology.IsBounded Ω)
    (all : AllReal Ω f) (zero : (0:ℂ) ∈ K) (zeroΩ : (0:ℂ) ∈ Ω)
    (inv : ∀ i, MapsTo (f i) K K) (real : ∀ x ∈ K, x.im = 0)
    (i : A) (a : ℝ) (size : 0 < |a| ∧ |a| < 1)
    (linear : ∀ z ∈ Ω, f i z = (a:ℂ)*z) (na : ¬ HolomorphicOverlaps.AffineIn Ω f) :
    Nonempty (Curve.Model Ω f) ∧ Sets.Shape Ω f 1 := by
  have F : RealMultipliers.Family Ω f :=
    ⟨⟨family.op,family.conn,bounded⟩,family.letter,family.moves⟩
  let S := RealMultipliers.products f
  have H : Normalized Ω S a := by
    obtain ⟨j,hj⟩ := family.moves _ zeroΩ
    exact ⟨F.system all,zeroΩ,abs_pos.mp size.1,by rw [Real.norm_eq_abs]; exact size.2,
      ⟨f i,generator_subset (mem_range_self i),linear⟩,
      ⟨f j,generator_subset (mem_range_self j),hj⟩⟩
  have hs : ∀ w : List A, RealMultipliers.word f w 0 ∈ K := by
    intro w
    induction w with
    | nil => exact zero
    | cons j w ih => exact inv j ih
  have line : ∀ z ∈ orbit S, ((1:ℂ)*z).im = 0 := by
    rintro _ ⟨_,⟨w,_,rfl⟩,rfl⟩
    rw [one_mul]
    exact real _ (hs w)
  let E := RealMultipliers.selected Ω S 1
  have pt : RealMultipliers.point 1 = Complex.ofReal := by
    funext t
    simp [RealMultipliers.point]
  have origin : (0:ℝ) ∈ E := by
    simpa only [RealMultipliers.coord,mul_zero,Complex.zero_re] using
      H.orbit_param one_ne_zero line H.zero_mem
  have inside : Complex.ofReal '' E ⊆ Ω := by
    rw [← pt]
    rintro _ ⟨t,ht,rfl⟩
    exact selected_subset ht
  have closed : IsOpen (Ω \ Complex.ofReal '' E) := by
    rw [← pt]
    exact open_complement family.op one_ne_zero
  have stable : ∀ j, MapsTo (f j) (Complex.ofReal '' E) (Complex.ofReal '' E) := by
    intro j
    rw [← pt]
    exact H.maps_selected one_ne_zero line (generator_subset (mem_range_self j))
  have bent : ¬ Curve.Straight Ω f :=
    fun h => na ⟨id,analyticOnNhd_id,injOn_id _,h⟩
  have chart : RealMultipliers.Chart Ω Ω id id :=
    ⟨family.op,family.op,mapsTo_id _,mapsTo_id _,fun _ _ => rfl,fun _ _ => rfl,
      analyticOnNhd_id,analyticOnNhd_id⟩
  have reg : RegularCurve (Complex.ofReal '' E) := by
    have e := chart.regular (d:=1) one_ne_zero S
    rw [pt,preimage_id] at e
    rwa [inter_eq_self_of_subset_right inside] at e
  refine ⟨⟨⟨family,bounded,E,open_selected family.op,origin,inside,closed,stable,
    i,a,size,linear,bent⟩⟩,Or.inl ⟨rfl,_,⟨_,mem_image_of_mem Complex.ofReal origin⟩,
    inside,closed,reg,?_⟩⟩
  rintro _ ⟨j,rfl⟩
  exact stable j

theorem curve_tree (family : OpenFamily Ω f) (bounded : Bornology.IsBounded Ω)
    (all : AllReal Ω f) (zero : (0:ℂ) ∈ K)
    (inv : ∀ i, MapsTo (f i) K K) (real : ∀ x ∈ K, x.im = 0)
    (i : A) (a : ℝ) (size : 0 < |a| ∧ |a| < 1)
    (linear : ∀ z ∈ Ω, f i z = (a:ℂ)*z) (na : ¬ HolomorphicOverlaps.AffineIn Ω f)
    (compact : IsCompact U) (zeroK : 0 ∈ U) (conn : IsPreconnected U) (inside : U ⊆ Ω)
    (stay : ∀ j, MapsTo (f j) U (interior U))
    (strict : ∀ j, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist (f j x) (f j y) < dist x y)
    (small : ∀ j, ∀ z ∈ U, ‖deriv (f j) z‖ < 1)
    (p : Process A) (hp : p.Positive)
    (thin : Reporting.dimension (p.law.map (codingPoint f 0)) < 1) :
    Reporting.Both f U p (Reporting.dimension (p.law.map (codingPoint f 0)) *
      originalExponent f 0 p) ∧ Statement p f U (codingPoint f 0) axial := by
  obtain ⟨⟨m⟩,shape⟩ := real_model family bounded all zero (inside zeroK) inv real i a size linear na
  exact ⟨Reporting.plane family shape inside ⟨_,stay i zeroK⟩ (inside zeroK) p hp thin,
    axis_tree m compact zeroK conn inside stay strict small p hp thin⟩

end CutOverlaps.History.Cube
end

/-! The remote tree estimate under the original nonaffine interval hypotheses. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Geometric Grid
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {U : Set ℝ} {J : Set ℂ} {r : Realized f U Unit} {q : Realized g J Unit}
    {p : Process A} {θ : ℝ} {N b : ℕ} {F V : Cells (Path A)}

open Lift Angles

/-- No simultaneous analytic affine coordinate on the interval. -/
def straight (f : A → ℝ → ℝ) : Prop :=
  ∃ H : ℝ → ℝ, AnalyticOnNhd ℝ H Line.segment ∧
    (∀ x ∈ Line.segment, deriv H x ≠ 0) ∧ InjOn H Line.segment ∧
    ∀ i, ∃ a b : ℝ, ∀ x ∈ Line.segment, H (f i x) = a * H x + b

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem no_chart (sys : Line.Interval f)
    (moves : ¬ ∃ z ∈ Line.segment, ∀ a, f a z = z) (bent : ¬ straight f) :
    ¬ Nonempty (Line.Chart f) := by
  rintro ⟨c⟩
  obtain ⟨u,an,reg,_⟩ := c.analytic_replacement sys moves (Classical.arbitrary A)
  apply bent
  refine ⟨u.h,an,reg,?_,?_⟩
  · intro x hx y hy eq
    have a := u.lower hx hy
    rw [eq,dist_self,mul_zero] at a
    exact dist_eq_zero.mp (le_antisymm a dist_nonneg)
  intro i
  refine ⟨u.m i,u.h (f i 0) - u.m i * u.h 0,?_⟩
  intro x hx
  linarith only [u.affine i x hx]

theorem line_tree (sys : Line.Interval f)
    (moves : ¬ ∃ z ∈ Line.segment, ∀ a, f a z = z) (bent : ¬ straight f)
    (p : Process A) (hp : p.Positive)
    (thin : Reporting.dimension (p.law.map (Line.point f)) < 1) :
    Statement p f Line.segment (Line.point f) scalar := by
  have inter : (interior Line.segment).Nonempty := by
    rw [Line.segment,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  obtain ⟨r,e,_⟩ := real_enclosure (I := Line.segment) isCompact_Icc (convex_Icc 0 1)
    inter sys.forward sys.analytic sys.slope isOpen_univ (subset_univ _)
  have sampling := sys.finiteAngles moves (no_chart sys moves bent) p hp r
  have bound (a) (x) (hx : x ∈ Line.segment) : ‖deriv (f a) x‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact (sys.slope a x hx).2
  rw [ratio r p hp isCompact_Icc ⟨_,Line.origin⟩ sys.forward sys.analytic bound
    (Line.point_eq r)] at thin
  obtain ⟨g,J,q,h,ev⟩ := compare e inter sys.forward
  have t := h.toAligned
  have c := line_compact (show IsCompact Line.segment from isCompact_Icc)
  have live := line_live (inter.mono interior_subset)
  have forward := t.trace.forward sys.forward
  have slope := t.trace.derivative e.slope
  have small := fun a x hx => (slope a x hx).2
  obtain ⟨df⟩ := Distortion.analytic r.system isCompact_Icc (r.contains.trans r.system.sub)
    sys.forward e.analytic bound
  obtain ⟨dg⟩ := Distortion.analytic q.system c (t.inside.trans q.system.sub)
    forward t.trace.hol small
  obtain ⟨θ,good⟩ := q.observation.coding.phase p.law
  have deficit : q.observation.ratio p < Fintype.card Unit := by
    rw [t.ratio df dg,Fintype.card_unit,Nat.cast_one]
    exact thin
  have tests := q.holomorphic_tests (modulus ℂ) (Distortion.standard_line _) p hp
    c live t.inside t.connected forward t.trace.hol small (t.trace.moves moves)
    deficit ((t.angles p).mpr sampling) θ
  obtain ⟨l⟩ := tests 4 (by decide)
  letI : CompactSpace Line.segment := isCompact_iff_compactSpace.mp isCompact_Icc
  refine of_tests (s := restrictedView h) (outer r h.forward) good l.cuts l.k l.events
    l.positive l.measurable l.mass (div_pos l.pos (by norm_num)) (remote h l)
    (direct_acts r h.forward) ?_ ?_ ?_
  · exact (measurable_subtype_coe.comp r.observation.on_core).subtype_mk
  · intro w
    rw [Line.point_eq r]
    rfl
  intro w j
  rw [Line.point_eq r]
  exact ev w j

end CutOverlaps.History.Cube
end
