import CutOverlaps.JunctionFocus

/-! The same measurable test is used on every spelling of a candidate packet. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
def width (C R : ℝ) := 2 * Aim.radius C R + 3

abbrev SeenPoint (A E : Type*) := List A × E

def shows (S : Similarities A E) (W : Submodule ℝ E) (j h : ℕ)
    (C R : ℝ) (U : ℝ → Set E) (s : List A) : Set (SeenPoint A E) :=
  {z | answer S W j s z.1 z.2 ∈ Flight.thick (U (Aim.residual j (Trip.factor S.ρ z.1)))
    ((Aim.radius C R+1)*period (h+h))}

def scene (S : Similarities A E) (W : Submodule ℝ E) (r G : List A) (x : Path A) :
    SeenPoint A E := (G,proj W (points S.f (r++G) (S.Y x)))

def near (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (o : E)
    (C : ℝ) (j : ℕ) (r s : List A) : Prop :=
  Trip.factor S.ρ r = Trip.factor S.ρ s ∧ (4:ℝ)^j * distance S p W o r s ≤ C

def visible (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (δ : ℝ) (j h : ℕ) (t s : List A) :=
  tolerance (δ/4*h) ≤ (4:ℝ)^j * ‖test S p W e o (plane S e W) t s‖

theorem near.refl (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (o : E)
    (pc : 0 ≤ C) (j : ℕ) (r : List A) : near S p W o C j r r :=
  ⟨rfl,by simpa [distance]⟩

theorem near.symm (z : near S p W o C j r s) : near S p W o C j s r := by
  refine ⟨z.1.symm,?_⟩
  unfold distance
  rw [norm_sub_rev,norm_sub_rev (action _ _ _ _)]
  exact z.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem open_thick (U : Set E) (r : ℝ) : IsOpen (Flight.thick U r) := by
  have eq : Flight.thick U r = ⋃ z ∈ U, Metric.ball z r := by
    ext x
    simp [Flight.thick,Metric.mem_ball]
  rw [eq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]

omit [Countable A] [MeasurableSingletonClass A] in
theorem shows_slice (S : Similarities A E) (W : Submodule ℝ E) (j h : ℕ)
    (C R : ℝ) (U : ℝ → Set E) (s G : List A) :
    MeasurableSet {x | (G,x) ∈ shows S W j h C R U s} := by
  have ca : Continuous (answer S W j s G) :=
    continuous_const.smul ((S.inverseRotation (s++G)).continuous.comp
      ((continuous_const.smul continuous_id).sub continuous_const))
  exact ca.measurable (open_thick (U (Aim.residual j (Trip.factor S.ρ G)))
    ((Aim.radius C R+1)*period (h+h))).measurableSet

end Signal
end CutOverlaps.History.Junction
end

/-! A true-list point always gives an explanation. A competing explanation implies a hit of the enlarged translated list. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]
variable {x : Path A} {y : Word A g} {U : ℝ → Set E}

def atPrice (S : Similarities A E) (q : Tag A) (j : ℕ) (l : List A) (y : Word A g) :=
  q.price S j l (Trip.factor S.ρ (List.ofFn y))

omit [Countable A] [MeasurableSingletonClass A] [BorelSpace E] in
theorem unfolds (S : Similarities A E) (W : Submodule ℝ E) (r s l : List A)
    (q : Tag A) (j h : ℕ) (C R : ℝ) (y : Word A g) (U : ℝ → Set E) (x : Path A) :
    let G := q.fill l (List.ofFn y)
    scene S W r G x ∈ shows S W j h C R U s ↔
      answer S W j s G (proj W (points S.f (r++G) (S.Y x))) ∈
        Flight.thick (U (atPrice S q j l y)) ((Aim.radius C R+1)*period (h+h)) := by
  intro G
  rw [atPrice,Tag.price_eq]
  rfl

theorem self_hit (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (w : S.stable p W) (e : E ≃ₗᵢ[ℝ] Space K) (tr : Safe S o R) (pc : 0 ≤ C)
    (short : Trip.factor S.ρ l ≤ period (h+h))
    (ok : near S p W o C (j+h) r t)
    (valid : spanCost S (q.fill l (List.ofFn y)) ≤ Flight.level j)
    (hit : blown S W (atPrice S q j l y) x ∈ U (atPrice S q j l y)) :
    scene S W r (q.fill l (List.ofFn y)) x ∈ shows S W j h C R U t := by
  apply (unfolds ..).mpr
  refine ⟨_,hit,?_⟩
  have h₁ := expected d po w tr short ok.1 ok.2 (near.refl S p W o pc j t).2 e q y x valid
  have zero : vector S W o j t t q l = 0 := by
    simp [vector,Aim.offset,Flight.diff,unturn]
  dsimp only at h₁
  rw [Tag.read_ratio,zero,slide,map_zero,map_zero,map_zero,map_zero,add_zero] at h₁
  exact h₁.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (period_pos _))

theorem cross_hit (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (w : S.stable p W) (e : E ≃ₗᵢ[ℝ] Space K) (tr : Safe S o R)
    (short : Trip.factor S.ρ l ≤ period (h+h))
    (ok : near S p W o C (j+h) r t) (far : near S p W o C j t s)
    (valid : spanCost S (q.fill l (List.ofFn y)) ≤ Flight.level j)
    (hit : scene S W r (q.fill l (List.ofFn y)) x ∈ shows S W j h C R U s) :
    blown S W (atPrice S q j l y) x +
      slide e (last S e q) (vector S W o j t s q l) (readWord (marker S e) y).unitaryPart ∈
      Flight.thick (U (atPrice S q j l y)) ((width C R-1)*period (h+h)) := by
  obtain ⟨z,hz,close⟩ := (unfolds ..).mp hit
  have h₁ := expected d po w tr short (ok.1.trans far.1) ok.2 far.2 e q y x valid
  dsimp only at h₁
  rw [Tag.read_ratio,dist_comm] at h₁
  refine ⟨z,hz,?_⟩
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₁ close).trans_le
    (by unfold width; linarith only [period_pos (h+h)]))

end Signal
end CutOverlaps.History.Junction
end

/-! Charge a false alarm to one translated first-list hit, with no direction-dependent deletion. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {L : Lists p S W h δ D (width C R) γ η} {T : Finset (List A)}

def accept (j : ℕ) (L : Lists p S W h δ D (width C R) γ η) (t : List A)
    (T : Finset (List A)) : Set (SeenPoint A E) :=
  shows S W j h C R L.first t \ ⋃ s ∈ T, shows S W j h C R L.second s

def read (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ)
    (r : List A) (q : Tag A) (l : List A) (y : Word A g)
    (U : Set (SeenPoint A E)) :=
  {x | spanCost S (q.fill l (List.ofFn y)) ≤ Flight.level j ∧
    scene S W r (q.fill l (List.ofFn y)) x ∈ U}

variable [BorelSpace E] [Countable A]

theorem accept_m (j : ℕ) (L : Lists p S W h δ D (width C R) γ η)
    (t : List A) (T : Finset (List A)) (G : List A) :
    MeasurableSet {z | (G,z) ∈ accept j L t T} := by
  let f := fun z : E => (G,z)
  change MeasurableSet (f ⁻¹' accept j L t T)
  rw [accept,preimage_diff,preimage_iUnion]
  refine (shows_slice ..).diff (MeasurableSet.iUnion fun s => ?_)
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun _ => shows_slice ..

variable [MeasurableSingletonClass A]

theorem reject (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (w : S.stable p W) (e : E ≃ₗᵢ[ℝ] Space K) (tr : Safe S o R) (pc : 0 ≤ C)
    (short : Trip.factor S.ρ l ≤ period (h+h))
    (ok : near S p W o C (j+h) r s) (far : near S p W o C j t s)
    (hs : s ∈ T) (q : Tag A) (y : Word A g) :
    p.μ.real (read S W j r q l y (accept j L t T)) ≤ η := by
  let a := atPrice S q j l y
  let v := slide e (Aim.last S e q) (vector S W o j s t q l) (readWord (marker S e) y).unitaryPart
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (L.false_hit a v)
  rintro x ⟨valid,first,not_second⟩
  constructor
  · exact fun good => not_second (mem_iUnion₂.mpr
      ⟨s,hs,self_hit d po w e tr pc short ok valid good⟩)
  obtain ⟨z,hz,dz⟩ := cross_hit d po w e tr short ok far.symm valid first
  exact ⟨z,hz,dz.trans_le
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (period_pos _).le)⟩

end Signal
end CutOverlaps.History.Junction
end

/-! Collect all scale-dependent inputs independently of the centers and their testing events. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {L : Lists p S W h δ D (width C R) γ η} {T : Finset (List A)}
variable {ν : Measure (Word A g)} {Z : Set (Path A)}

structure Trial (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (C R D δ γ θ τ : ℝ) (h : ℕ)
    (q : Tag A) (ν : Measure (Word A g)) (Z : Set (Path A)) : Prop where
  data : IntegrableWords p S
  origin : o ∈ S.carrier p
  stable : S.stable p W
  safe : Safe S o R
  scale : 1 ≤ C
  short : ∀ x : Path A, Trip.factor S.ρ (chunk g x) ≤ period (h+h)
  tiny : tolerance (δ/2*h)*(1+R) ≤ Trip.factor S.ρ q.1
  regular : MeasurableSet Z
  common : p.μ.real Zᶜ ≤ γ
  charges : ∀ u : Detect.Form E, (∀ z ∈ (S.carrier p).directionᗮ, u.2 z = 0) →
    p.μ.real (Z ∩ Relay.missForm S o u g (tolerance (δ/4*h))) ≤ θ
  tests : Tests (marker S e) τ ν
  precision : τ * ((1+R)*C) ≤ period (h+h)
  nonneg : 0 ≤ τ
  arcs : ∀ v ∈ ArcTest.field p S W, ‖v‖ ≤ (1+R)*C → tolerance (δ*h) ≤ ArcTest.speed S e W v →
    Fan p S e W δ D (width C R) h v

variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]

def slow (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (e : E ≃ₗᵢ[ℝ] Space K)
    (o : E) (q : Tag A) (g h : ℕ) (δ : ℝ) (t s : List A) :=
  Relay.missForm S o (pretest S p W e o t s q) g (tolerance (δ/4*h))

variable (trial : Trial p S W e o C R D δ γ θ τ h q ν Z)
include trial

theorem slow_charge (t s : List A) :
    p.μ.real (Z ∩ slow S p W e o q g h δ t s) ≤ θ :=
  trial.charges _ (pretest_kill trial.data W e o t s q)

theorem found {x : Path A} (high : visible S p W e o δ j h t s)
    (fast : x ∉ slow S p W e o q g h δ t s) :
    tolerance (δ*h) ≤ ArcTest.speed S e W (vector S W o j t s q (chunk g x)) := by
  rw [Aim.speed_eq trial.data trial.origin trial.stable]
  have bound := affordable trial.safe.trap q e p W t s trial.tiny high
  exact bound.trans (mul_le_mul_of_nonneg_left (not_lt.mp fast) (by positivity))

theorem trial_fan {x : Path A} (far : near S p W o C j t s)
    (high : visible S p W e o δ j h t s) (fast : x ∉ slow S p W e o q g h δ t s) :
    Fan p S e W δ D (width C R) h (vector S W o j t s q (chunk g x)) ∧
    τ * ‖vector S W o j t s q (chunk g x)‖ ≤ period (h+h) := by
  have bound := vector_bound (q := q) (l := chunk g x)
    trial.data trial.origin trial.safe.trap far.2
  exact ⟨trial.arcs _ (effective trial.data trial.origin trial.stable far.1 e j q _) bound
    (found trial high fast),(mul_le_mul_of_nonneg_left bound trial.nonneg).trans trial.precision⟩

end Signal
end CutOverlaps.History.Junction
end

/-! A competing explanation costs exponentially little whenever the affine test was detected. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {L : Lists p S W h δ D (width C R) γ η} {T : Finset (List A)}
def lossEvent (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ)
    (r : List A) (q : Tag A) (U : Set (SeenPoint A E))
    (g : ℕ) (x : Path A) (y : Word A g) :=
  read S W j r q (chunk g x) y U

def collision (j : ℕ) (L : Lists p S W h δ D (width C R) γ η)
    (r s : List A) (q : Tag A) (g : ℕ) (x : Path A) (y : Word A g) :=
  L.good (atPrice S q j (chunk g x) y) ∩ lossEvent S W j r q (shows S W j h C R L.second s) g x y

variable {ν : Measure (Word A g)} [IsProbabilityMeasure ν]

theorem at_most_one (p : Law A) (U : Set (Path A)) : p.μ.real U ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

variable [MeasurableSingletonClass A] [Countable A]

theorem price_int (ν : Measure (Word A g)) [IsProbabilityMeasure ν]
    (p : Law A) (U : Word A g → Set (Path A)) :
    Integrable (fun y => p.μ.real (U y)) ν :=
  Bridge.Seam.bound_int (measurable_of_countable _) (fun _ => measureReal_nonneg)
    (fun _ => at_most_one ..)

variable [BorelSpace E] {Z : Set (Path A)} {x : Path A}
variable (trial : Trial p S W e o C R D δ γ θ τ h q ν Z)
include trial

omit [IsProbabilityMeasure ν] in
theorem collide (L : Lists p S W h δ D (width C R) γ η)
    (ok : near S p W o C (j+h) r t) (far : near S p W o C j t s)
    (high : visible S p W e o δ j h t s)
    (fast : x ∉ slow S p W e o q g h δ t s) :
    (∫ y, p.μ.real (collision j L r s q g x y) ∂ν) ≤ 5/2 * η := by
  obtain ⟨fan,small⟩ := trial_fan trial far high fast
  apply averaged L trial.tests fan small (last_mem S e q)
    (q.price S j (chunk g x)) (fun _ => Aim.residual_nn _ _)
  rintro y z ⟨good,valid,hit⟩
  dsimp only
  rw [Tag.read_ratio]
  exact ⟨good,cross_hit trial.data trial.origin trial.stable e trial.safe
    (trial.short x) ok far valid hit⟩

end Signal
end CutOverlaps.History.Junction
end

/-! Both common exceptions are charged before taking the union over candidate centers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {L : Lists p S W h δ D (width C R) γ η} {T : Finset (List A)}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]
variable {ν : Measure (Word A g)} [IsProbabilityMeasure ν] {Z : Set (Path A)} {x : Path A}
variable (trial : Trial p S W e o C R D δ γ θ τ h q ν Z)
include trial

omit [IsProbabilityMeasure ν] in
theorem fail (L : Lists p S W h δ D (width C R) γ η)
    (ok : near S p W o C (j+h) r t) (T : Finset (List A)) (x : Path A) (y : Word A g) :
    p.μ.real (lossEvent S W j r q (accept j L t T)ᶜ g x y) ≤
      2*γ + ∑ s ∈ T, p.μ.real (collision j L r s q g x y) := by

  let a := atPrice S q j (chunk g x) y
  let U := {z | blown S W a z ∉ L.first a}
  let V := (L.good a)ᶜ
  let F := fun s => collision j L r s q g x y
  have cap : p.μ.real (U ∪ V) ≤ 2*γ :=
    (measureReal_union_le _ _).trans ((add_le_add (L.hit a) (L.high a)).trans_eq (two_mul _).symm)
  refine le_trans (b := p.μ.real (U ∪ V ∪ ⋃ s ∈ T, F s)) (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add cap (measureReal_biUnion_finset_le _ _)))
  rintro z ⟨valid,no⟩
  by_cases bad : z ∈ U ∪ V
  · exact Or.inl bad
  have hit := self_hit trial.data trial.origin trial.stable e trial.safe
    (zero_le_one.trans trial.scale) (trial.short x) ok valid
    (show blown S W a z ∈ L.first a from not_not.mp (fun h => bad (Or.inl h)))
  have yes : scene S W r (q.fill (chunk g x) (List.ofFn y)) z ∈
      ⋃ s ∈ T, shows S W j h C R L.second s :=
    not_not.mp (fun h => no ⟨hit,h⟩)
  obtain ⟨s,hs,found⟩ := mem_iUnion₂.mp yes
  exact Or.inr (mem_iUnion₂.mpr ⟨s,hs,not_not.mp (fun h => bad (Or.inr h)),valid,found⟩)

theorem one (L : Lists p S W h δ D (width C R) γ η)
    (ok : near S p W o C (j+h) r t) (far : near S p W o C j t s)
    (high : visible S p W e o δ j h t s) (hx : x ∈ Z) (nn : 0 ≤ η) :
    (∫ y, p.μ.real (collision j L r s q g x y) ∂ν) ≤
      5/2*η + Bridge.bit (Z ∩ slow S p W e o q g h δ t s) x := by
  by_cases missed : x ∈ slow S p W e o q g h δ t s
  · rw [Bridge.bit,indicator_of_mem (show x ∈ Z ∩ _ from ⟨hx,missed⟩)]
    have up := integral_mono (price_int ν p (collision j L r s q g x))
      (integrable_const 1) (fun _ => at_most_one ..)
    simpa only [integral_const,probReal_univ,one_smul] using up.trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ 5/2*η))
  exact (collide trial L ok far high missed).trans
    (le_add_of_nonneg_right (Bridge.bit_range _ _).1)

end Signal
end CutOverlaps.History.Junction
end

/-! Integrate the conditional cost over the independent pilot and rotation words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
def row (p : Law A) (ν : Measure (Word A g)) (S : Similarities A E) (W : Submodule ℝ E)
    (j : ℕ) (r : List A) (q : Tag A) (U : Set (SeenPoint A E)) (x : Path A) :=
  ∫ y, p.μ.real (lossEvent S W j r q U g x y) ∂ν

def fee (p : Law A) (ν : Measure (Word A g)) (S : Similarities A E) (W : Submodule ℝ E)
    (j : ℕ) (r : List A) (q : Tag A) (U : Set (SeenPoint A E)) :=
  ∫ x, row p ν S W j r q U x ∂p.μ

variable [MeasurableSingletonClass A] [Countable A]
variable {ν : Measure (Word A g)} [IsProbabilityMeasure ν] {U : Set (SeenPoint A E)}

theorem row_le (x : Path A) : row p ν S W j r q U x ≤ 1 := by
  have h := integral_mono (price_int ν p (lossEvent S W j r q U g x))
    (integrable_const (1:ℝ)) (fun _ => at_most_one ..)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem row_int : Integrable (row p ν S W j r q U) p.μ := by
  apply Bridge.Seam.bound_int _ (fun _ => integral_nonneg fun _ => measureReal_nonneg)
    (fun x => row_le (ν := ν) x)
  let f (w : Word A g) := ∫ y : Word A g, p.μ.real (read S W j r q (List.ofFn w) y U) ∂ν
  have e : row p ν S W j r q U = f ∘ block 0 g := by
    funext x
    simp only [row,lossEvent,Relay.chunk_eq]
    rfl
  change Measurable (row p ν S W j r q U)
  rw [e]
  exact (measurable_of_countable _).comp (measurable_block _ _)

end Signal
end CutOverlaps.History.Junction
end

/-! One sum over all competitors, after removing the common exceptional pilot words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {L : Lists p S W h δ D (width C R) γ η} {T : Finset (List A)}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]
variable {ν : Measure (Word A g)} [IsProbabilityMeasure ν] {Z : Set (Path A)} {x : Path A}
variable (trial : Trial p S W e o C R D δ γ θ τ h q ν Z)
include trial

theorem subtotal (L : Lists p S W h δ D (width C R) γ η)
    (ok : near S p W o C (j+h) r t)
    (compete : ∀ s ∈ T, near S p W o C j t s ∧ visible S p W e o δ j h t s)
    (hx : x ∈ Z) (nn : 0 ≤ η) :
    row p ν S W j r q (accept j L t T)ᶜ x ≤ 2*γ +
      ∑ s ∈ T, (5/2*η + Bridge.bit (Z ∩ slow S p W e o q g h δ t s) x) := by
  let f (s : List A) (y : Word A g) := p.μ.real (collision j L r s q g x y)
  have integ (s) (_ : s ∈ T) : Integrable (f s) ν := price_int ν p _
  have bound := integral_mono (price_int ν p (lossEvent S W j r q (accept j L t T)ᶜ g x))
    ((integrable_const (2*γ)).add (integrable_finset_sum T integ)) (fail trial L ok T x)
  simp only [Pi.add_apply] at bound
  rw [integral_add (integrable_const _) (integrable_finset_sum T integ),
    integral_finset_sum T integ,integral_const,probReal_univ,one_smul] at bound
  exact bound.trans (add_le_add le_rfl (Finset.sum_le_sum fun s hs =>
    one trial L ok (compete s hs).1 (compete s hs).2 hx nn))

theorem false_cost (L : Lists p S W h δ D (width C R) γ η)
    (ok : near S p W o C (j+h) r s) (far : near S p W o C j t s) (hs : s ∈ T) :
    fee p ν S W j r q (accept j L t T) ≤ η := by
  have bd (x : Path A) : row p ν S W j r q (accept j L t T) x ≤ η := by
    have d := integral_mono (price_int ν p (lossEvent S W j r q (accept j L t T) g x))
      (integrable_const η) (reject trial.data trial.origin trial.stable e trial.safe
        (zero_le_one.trans trial.scale) (trial.short x) ok far hs q)
    simpa only [integral_const,probReal_univ,one_smul] using d
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono row_int (integrable_const η) bd

end Signal
end CutOverlaps.History.Junction
end

/-! Joint acceptance and rejection estimates for the independent experiment with any fixed three bridges. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {L : Lists p S W h δ D (width C R) γ η} {T : Finset (List A)}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]
variable {ν : Measure (Word A g)} [IsProbabilityMeasure ν] {Z : Set (Path A)} {x : Path A}
variable (trial : Trial p S W e o C R D δ γ θ τ h q ν Z)
include trial

theorem true_cost (L : Lists p S W h δ D (width C R) γ η)
    (ok : near S p W o C (j+h) r t)
    (compete : ∀ s ∈ T, near S p W o C j t s ∧ visible S p W e o δ j h t s)
    (ng : 0 ≤ γ) (nn : 0 ≤ η) :
    fee p ν S W j r q (accept j L t T)ᶜ ≤ 3*γ + T.card * (5/2*η + θ) := by
  let H (s : List A) := Z ∩ slow S p W e o q g h δ t s
  let f (s : List A) (x : Path A) := 5/2*η + Bridge.bit (H s) x
  have mh (s) : MeasurableSet (H s) := trial.regular.inter
    (chunk_m g (fun u => ‖Relay.evalAt o (pretest S p W e o t s q) (points S.f u o)‖ <
      tolerance (δ/4*h) * ‖pretest S p W e o t s q‖))
  have ii (s) : Integrable (Bridge.bit (H s)) p.μ :=
    Bridge.unit_int (Bridge.bit_m (mh s)) (Bridge.bit_abs _)
  have it (s) (_ : s ∈ T) : Integrable (f s) p.μ :=
    (integrable_const _).add (ii s)
  have cap (s) : ∫ x, f s x ∂p.μ ≤ 5/2*η + θ := by
    unfold f
    rw [integral_add (integrable_const _) (ii s),Bridge.bit_mass p (mh s),
      integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl (slow_charge trial _ _)
  have side (x : Path A) : row p ν S W j r q (accept j L t T)ᶜ x ≤
      Bridge.bit Zᶜ x + 2*γ + ∑ s ∈ T, f s x := by
    by_cases z : x ∈ Z
    · rw [Bridge.bit,indicator_of_notMem (notMem_compl_iff.mpr z),zero_add]
      exact subtotal trial L ok compete z nn
    have non : 0 ≤ ∑ s ∈ T, f s x := Finset.sum_nonneg fun s _ =>
      add_nonneg (by positivity) (Bridge.bit_range _ _).1
    rw [Bridge.bit,indicator_of_mem (show x ∈ Zᶜ from z)]
    exact (row_le _).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*γ)).trans
      (le_add_of_nonneg_right non))

  have iz : Integrable (Bridge.bit Zᶜ) p.μ :=
    Bridge.unit_int (Bridge.bit_m trial.regular.compl) (Bridge.bit_abs _)
  have price := integral_mono row_int
    ((iz.add (integrable_const (2*γ))).add (integrable_finset_sum T it)) side
  simp only [Pi.add_apply] at price
  have ih : Integrable (fun x => Bridge.bit Zᶜ x + 2*γ) p.μ := iz.add (integrable_const _)
  rw [integral_add ih (integrable_finset_sum T it),
    integral_add iz (integrable_const _),integral_finset_sum T it,Bridge.bit_mass p trial.regular.compl,
    integral_const,probReal_univ,one_smul] at price
  apply price.trans
  apply add_le_add (by linarith only [trial.common] : p.μ.real Zᶜ + 2*γ ≤ 3*γ)
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := T) fun s _ => cap s)

end Signal
end CutOverlaps.History.Junction
end

/-! A single test works for every one of the finitely many possible bridges. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
def readable (U : Set (SeenPoint A E)) := ∀ G, MeasurableSet {z | (G,z) ∈ U}

def Works (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (Q : Finset (Tag A)) (ν : Measure (Word A g))
    (C δ a b : ℝ) (h : ℕ) : Prop :=
  ∀ j t (T : Finset (List A)), (T.card:ℝ) * tolerance a ≤ 1 →
    (∀ s ∈ T, near S p W o C j t s ∧ visible S p W e o δ j h t s) →
    ∃ U : Set (SeenPoint A E), readable U ∧ ∀ q ∈ Q,
      (∀ r, near S p W o C (j+h) r t → fee p ν S W j r q Uᶜ ≤ b) ∧
      ∀ s ∈ T, ∀ r, near S p W o C (j+h) r s →
        fee p ν S W j r q U ≤ b * tolerance (a+a)

variable {a b : ℝ} {Q : Finset (Tag A)} {ν : Measure (Word A g)}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A]

variable [IsProbabilityMeasure ν]

theorem works (L : Lists p S W h δ D (width C R) γ η)
    (trials : ∀ q ∈ Q, ∃ Z, Trial p S W e o C R D δ γ θ τ h q ν Z)
    (ng : 0 ≤ γ) (nn : 0 ≤ η) (ne : 0 ≤ b - 3*γ)
    (budget : 5/2*η+θ ≤ (b-3*γ)*tolerance a) (hit : η ≤ b*tolerance (a+a)) :
    Works p S W e o Q ν C δ a b h := by
  intro j t T cap compete
  refine ⟨accept j L t T,accept_m j L t T,?_⟩
  intro q hq
  obtain ⟨Z,tr⟩ := trials q hq
  constructor
  · intro r ok
    apply (true_cost tr L ok compete ng nn).trans
    have bound : T.card * (5/2*η+θ) ≤ b-3*γ := (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg T.card)).trans
      (by rw [mul_left_comm]; exact mul_le_of_le_one_right ne cap)
    linarith only [bound]
  intro s hs r ok
  exact (false_cost tr L ok (compete s hs).1 hs).trans hit

end Signal
end CutOverlaps.History.Junction
end

/-! Choose the packet exponent before choosing the logarithmic horizon. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}

variable {a b c κ : ℝ}

theorem absorbed (pc : a < c) (pb : 0 < b) :
    ∀ᶠ h : ℕ in atTop, tolerance (c*h) ≤ b*tolerance (a*h) := by
  filter_upwards [(Book.decay (sub_pos.mpr pc) 1).eventually_lt_const pb] with h hi
  rw [one_mul] at hi
  rw [show c*h = (c-a)*h + a*h by ring,Grid.tolerance_add]
  exact mul_le_mul_of_nonneg_right hi.le (tolerance_pos _).le

def room (δ κ b c α : ℝ) (h : ℕ) : Prop :=
  let a := κ*((h+h:ℕ):ℝ)
  (a+a)+(a+a)+2 ≤ δ/4*h ∧ (a+a)+(a+a)+2 ≤ (h:ℝ)+h ∧
    5/2*tolerance (c*h) + tolerance (α*h) ≤ (b-3*(b/6))*tolerance a ∧
    tolerance (c*h) ≤ b*tolerance (a+a)

theorem rates (pd : 0 < δ) (pb : 0 < b) (pc : 0 < c) (pr : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ h : ℕ in atTop, room δ κ b c α h := by
  let κ := min (min (δ/4) 2 / 16) (min c α / 8)
  have pk : 0 < κ := by unfold κ; positivity
  have l : κ ≤ min (δ/4) 2 / 16 := min_le_left _ _
  have r : κ ≤ min c α / 8 := min_le_right _ _
  have hd : 16*κ ≤ δ/4 := by linarith only [l,min_le_left (δ/4) (2:ℝ)]
  have hm : 16*κ ≤ 2 := by linarith only [l,min_le_right (δ/4) (2:ℝ)]
  have hc : 4*κ < c := by linarith only [r,pk,min_le_left c α]
  have ha : 2*κ < α := by linarith only [r,pk,min_le_right c α]
  refine ⟨κ,pk,?_⟩
  filter_upwards [Book.absorbs (by positivity : 0 < 8*κ) 2,
    absorbed (by linarith only [hc,pk] : 2*κ < c) (by positivity : 0 < b/10),
    absorbed ha (by positivity : 0 < b/10),absorbed hc pb] with h base u v z
  dsimp only [room]
  rw [Nat.cast_add,show κ*((h:ℝ)+h) = 2*κ*h by ring,show 2*κ*h + 2*κ*h = 4*κ*h by ring]
  refine ⟨?_,?_,?_,z⟩
  · linarith only [base,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) h)]
  · linarith only [base,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) h)]
  linarith only [u,v,mul_pos pb (tolerance_pos (2*κ*h))]

end Signal
end CutOverlaps.History.Junction
end

/-! Uniform admissibility of one half-stage over all sufficiently long trials. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A] [Nonempty A]
variable {a b c κ : ℝ}

def Ready (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (Q : Finset (Tag A)) (C b δ κ D : ℝ) (h : ℕ) :=
  let a := κ*((h+h:ℕ):ℝ)
  (a+a)+(a+a)+2 ≤ δ/4*h ∧ (a+a)+(a+a)+2 ≤ (h:ℝ)+h ∧
  ∀ {g : ℕ} {ν : Measure (Word A g)} [IsProbabilityMeasure ν] {τ : ℝ}, h ≤ g →
    (∀ x : Path A, Trip.factor S.ρ (chunk g x) ≤ period (h+h)) →
    Tests (marker S e) τ ν → 0 ≤ τ → τ*D ≤ period (h+h) →
    Works p S W e o Q ν C δ a b h

theorem prepare (d : IntegrableWords p S) (po : o ∈ S.carrier p) (w : S.stable p W)
    (arc : Flight.ArcTest S p W) (e : E ≃ₗᵢ[ℝ] Space K) (Q : Finset (Tag A))
    (pc : 1 ≤ C) (pb : 0 < b) :
    ∃ δ κ D : ℝ, 0 < δ ∧ 0 < κ ∧ 0 < D ∧
      ∀ᶠ h : ℕ in atTop, Ready p S W e o Q C b δ κ D h := by
  obtain ⟨R,tr⟩ := Aim.safe d o
  have pr : 0 < R := zero_lt_one.trans_le tr.trap.pos
  have pC := zero_lt_one.trans_le pc
  have pw : 1 ≤ width C R := by
    unfold width Aim.radius
    linarith only [show 0 < 2*((1+R)*C+C*R) by positivity]
  have pg : 0 < b/6 := by positivity
  obtain ⟨δ,c,pd,pcc,ls⟩ := ArcTest.lists arc
  have pos : 0 < (1+R)*C := by positivity
  obtain ⟨D,dd,fs⟩ := ArcTest.fans d w e pos pd
  have log := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨α,pa,probe⟩ := Relay.probes d po pg (by positivity : 0 < δ/4*Real.log 2)
  obtain ⟨κ,pk,rate⟩ := rates pd pb pcc (div_pos pa log)
  refine ⟨δ,κ,(1+R)*C,pd,pk,pos,?_⟩
  have tiny : ∀ᶠ h : ℕ in atTop, ∀ q ∈ Q, tolerance (δ/2*h)*(1+R) ≤ Trip.factor S.ρ q.1 := by
    apply (eventually_all_finset Q).mpr
    intro q _
    filter_upwards [(Book.decay (by positivity : 0 < δ/2) (1+R)).eventually_lt_const
      (Trip.factor_pos S.pos q.1)] with h hh
    rw [mul_comm]
    exact hh.le
  filter_upwards [rate,tiny,probe,fs (width C R),ls D (width C R) _ dd pw pg] with
    h rate small pro fan lists
  obtain ⟨Z,mZ,mass,bad⟩ := pro
  obtain ⟨room₁,room₂,cap,hit⟩ := rate
  refine ⟨room₁,room₂,?_⟩
  intro g ν _ τ hg short tests pn prec
  apply works lists.some (τ := τ) ?_ pg.le (tolerance_pos _).le (by linarith only [pb]) cap hit
  intro q hq
  refine ⟨Z,d,po,w,tr,pc,short,small q hq,mZ,mass,?_,tests,prec,pn,fan⟩
  intro u hu
  rw [tol_exp,tol_exp,show δ/4*h*Real.log 2 = δ/4*Real.log 2*h by ring,
    show α/Real.log 2*h*Real.log 2 = α*h by field_simp]
  exact bad g hg u hu

end Signal
end CutOverlaps.History.Junction
end

/-! Logarithmic windows grow at most linearly along the geometric schedule. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {k i a d M : ℕ}

theorem window_cap (big : 2 ≤ k) (pn : 0 < n) (a d M : ℕ) :
    ∃ B : ℝ, ∀ i : ℕ, Levels.window d M (k^(i+2)*n*(k^(i+2)*n)*a) ≤ B * (i+1:ℝ) := by
  have pk : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from big)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from pn)
  have c := Real.log_pos pk
  have b := Real.log_nonneg nn
  have r : 0 ≤ Real.log ((a:ℝ)+3) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have t := Real.log_pos (by norm_num : (1:ℝ)<2)
  let T := 4*Real.log k + 2*Real.log n + Real.log ((a:ℝ)+3)
  refine ⟨(M:ℝ)*(2*d+1)*(1+T/Real.log 2),fun i => ?_⟩
  let g := k^(i+2)*n
  have ge : 1 ≤ (g:ℝ) := by
    unfold g
    push_cast
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ pk.le) nn
  have gp : 0 < (g:ℝ) := zero_lt_one.trans_le ge
  have mx : ((g*g*a+3:ℕ):ℝ) ≤ (g:ℝ)*g*(a+3) := by
    push_cast
    nlinarith only [ge]
  have hl := Real.log_le_log (by positivity) mx
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul gp.ne' gp.ne'] at hl
  have lg : Real.log g = ((i:ℝ)+2)*Real.log k + Real.log n := by
    unfold g
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    rfl
  have bound : Real.log ((g*g*a+3:ℕ):ℝ) ≤ T * (i+1:ℝ) := by
    rw [lg] at hl
    unfold T
    linarith only [hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) c.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) r]
  rw [Levels.window,Grid.symbolBits,← mul_assoc (M:ℝ),mul_assoc ((M:ℝ)*(2*d+1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 1 + Real.log ((g*g*a+3:ℕ):ℝ)/Real.log 2 ≤ _
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (div_le_div_of_nonneg_right bound t.le)

end Signal
end CutOverlaps.History.Junction
end

/-! Room for a fixed shift of the comparison precision and for contraction of the pilot. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable {k : ℕ} {u : ℕ → ℕ}

theorem ahead (fast : Offer.superlinear u) (B : ℝ) (pd : 0 < D) :
    ∀ᶠ i : ℕ in atTop, ∀ L : ℕ, (L:ℝ) ≤ B*(i+1:ℝ) → period (u i)*D ≤ period L := by
  obtain ⟨N,hn⟩ := ((Book.decay (by norm_num : (0:ℝ)<1) D).eventually_lt_const zero_lt_one).exists
  rw [one_mul,mul_comm] at hn
  obtain ⟨m,hm⟩ := exists_nat_gt (B+N)
  filter_upwards [fast m] with i hi
  intro L h
  have spare : (L:ℝ) + N ≤ u i := by
    have hi' : (m:ℝ)*((i:ℝ)+1) ≤ u i := by exact_mod_cast hi
    linarith only [hi',h,mul_le_mul_of_nonneg_right hm.le (by positivity : 0 ≤ (i:ℝ)+1),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) i)]
  have le : period (u i) ≤ period (L+N) := tolerance_anti (by rwa [Nat.cast_add])
  refine (mul_le_mul_of_nonneg_right le pd.le).trans ?_
  rw [Orbit.mesh,mul_assoc]
  exact mul_le_of_le_one_right (period_pos _).le hn.le

theorem quicker (big : 2 ≤ k) (pn : 0 < n) (B : ℝ) (pa : 0 < α) :
    ∀ᶠ i : ℕ in atTop, B*(i+1:ℝ) ≤ ((k^(i+2)*n:ℕ):ℝ)*α := by
  have pk : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from big)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 1 pk).const_mul (2*|B|)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const pa,eventually_ge_atTop 1] with i lo hi
  rw [pow_one,←mul_div_assoc] at lo
  have pos := zero_lt_one.trans pk
  have u := (div_lt_iff₀ (by positivity)).mp lo
  have hh : (k:ℝ)^i ≤ ((k^(i+2)*n:ℕ):ℝ) := by
    push_cast
    exact (pow_le_pow_right₀ pk.le (Nat.le_add_right i 2)).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ n from pn)))
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  linarith only [u,mul_le_mul_of_nonneg_right hh pa.le,
    mul_le_mul_of_nonneg_left hi' (abs_nonneg B),
    mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity : 0 ≤ (i:ℝ)+1)]

end Signal
end CutOverlaps.History.Junction
end

/-! A law of turns serving every test on a long source block. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace Signal
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer

open Similarities Flight Contact ArcTest
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o z v : E}
    {j h n g : ℕ} {C B R D δ : ℝ} {r s t l G : List A}
open Aim
variable {q : Tag A} {u v₁ v₂ : List A} {γ η θ τ α : ℝ}
variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A] [Nonempty A]

def Fit (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (D : ℝ)
    (d M n : ℕ) (ν : Measure (Word A g)) : Prop :=
  ∀ h : ℕ, ((h+h:ℕ):ℝ) ≤ Levels.window d M n → h ≤ g ∧
    (∀ x : Path A, Trip.factor S.ρ (chunk g x) ≤ period (h+h)) ∧
    ∃ τ : ℝ, Tests (marker S e) τ ν ∧ 0 ≤ τ ∧ τ * D ≤ period (h+h)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem schedule (data : IntegrableWords p S) (e : E ≃ₗᵢ[ℝ] Space K) (pd : 0 < D)
    (a d M : ℕ) :
    ∃ᶠ g : ℕ in atTop, ∃ ν : Measure (Word A g), IsProbabilityMeasure ν ∧
      ν ≤ (16 : ℝ≥0∞) • Layer.source p g ∧ Fit S e D d M (g*g*a) ν := by
  obtain ⟨P⟩ := ArcTest.plans data.trivial data.positive (marker S e)
  obtain ⟨B,cap⟩ := window_cap P.big P.pos a d M
  obtain ⟨α,pa,base⟩ := data.loss_floor
  have l := (ladders pa base).1
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply frequently_atTop.2
  intro u
  obtain ⟨i,⟨hi,lg,sh⟩,az⟩ := (((eventually_ge_atTop u).and
    ((quicker P.big P.pos B (α:=1) zero_lt_one).and
    (quicker P.big P.pos (B*Real.log 2) pa))).and (ahead P.fast B pd)).exists
  have hi' : i ≤ P.k^(i+2)*P.n := (Nat.le_add_right i 2).trans
    ((Nat.lt_pow_self P.big).le.trans (Nat.le_mul_of_pos_right _ P.pos))
  refine ⟨_,hi.trans hi',P.law i,P.prob i,P.dom i,?_⟩
  intro h hh
  have enough := hh.trans (cap i)
  refine ⟨?_,?_,_,P.tests i,(period_pos _).le,az _ enough⟩
  · rw [mul_one] at lg
    exact (Nat.le_add_right h h).trans (by exact_mod_cast (enough.trans lg))
  intro x
  have ll := l.lower (P.k^(i+2)*P.n) x
  unfold front spanCost at ll
  rw [← ArcTest.depth_two,←Real.log_le_iff_le_exp (Trip.factor_pos S.pos _)]
  unfold ArcTest.depth
  rw [Nat.cast_add] at enough
  linarith only [ll,sh,mul_le_mul_of_nonneg_right enough lp.le]

end Signal
end CutOverlaps.History.Junction
end
