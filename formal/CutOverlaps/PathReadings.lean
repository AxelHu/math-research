import CutOverlaps.PathKernel

noncomputable section

/-! One fixed choice of the test starts. A survey
records an actual finite spelling tuple read from the
source process. It contains no posterior distributions
or exceptional mask. -/

open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags

universe uA uK

variable {A : Type uA} {K : Type uK} [MeasurableSpace A] [Nonempty A] [Fintype K]

structure Survey (p : Process A) (f : A → AddMonoid.End (Space K))
    (c : A → Space K) (τ : A → ℝ) (d : ℕ) (S : Finset ℕ) where
  E : Type uA
  L : Type uK
  m : ℕ
  laws : Fin m → Law E
  joint : Measure (Samples laws)
  prob : IsProbabilityMeasure joint
  read : Path A → Samples laws
  source : MeasurePreserving read p.law joint
  marginal : Predict.marginals laws joint
  frames : Frames E L K m
  view : View frames
  pick : ℕ → Fin m
  distinct : Set.InjOn pick S
  word : ℕ → E → Word A d
  reads : ∀ i ∈ S, ∀ x, word i (Rectangle.value laws (pick i) (read x)) = block i d x
  clock : ∀ i ∈ S, ∀ x, (view.index laws (pick i) (read x):ℤ) = tick τ x i
  relative : ∀ i ∈ S, ∀ z,
    view.relative (pick i) z = Affine.point f c d (extend (word i z))
  unit : ∀ i ∈ S, ∀ z, view.value laws (pick i) z ∈ Dyadic.ball K

namespace Survey

variable {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {d : ℕ} {S : Finset ℕ} (a : Survey p f c τ d S)

instance : IsProbabilityMeasure a.joint := a.prob

def tests := S.image a.pick

theorem size : a.tests.card = S.card := Finset.card_image_of_injOn a.distinct

def mask (η : ℝ) (n l : ℕ) (x : Path A) :=
  a.frames.marked a.laws η n l (a.read x)

theorem measurable (η : ℝ) (n l : ℕ) (C : Finset ℤ) :
    MeasurableSet {x | a.mask η n l x = C} :=
  a.source.measurable (show MeasurableSet {y | a.frames.marked a.laws η n l y = C}
    from (Set.toFinite _).measurableSet)

theorem finite (η : ℝ) (n l : ℕ) :
    Integrable (fun x => ((a.mask η n l x).card:ℝ)) p.law :=
  Kernel.integrable a.source (fun y => ((a.frames.marked a.laws η n l y).card:ℝ))

def wordLaw (η : ℝ) (n : ℕ) (x : Path A) (i : ℕ) :=
  Kernel.draw (a.frames.data a.laws η n (a.pick i)) a.joint
    (fun y => a.word i (Rectangle.value a.laws (a.pick i) y)) (a.read x)

theorem posterior (η : ℝ) (n l : ℕ) {i : ℕ} (hi : i ∈ S) :
    Posterior p.law (block i d) (fun x => translated (a.mask η n l x) (tick τ x i))
      (fun x => a.wordLaw η n x i) := by
  have h := Kernel.pull_posterior a.source _
    (fun y => a.word i (Rectangle.value a.laws (a.pick i) y))
    (a.view.visible a.laws η n l (a.pick i))
  simp only [a.reads i hi,View.mask,a.clock i hi] at h
  exact h

end Survey
end CutOverlaps.Dictionary

/-! The posterior word law is projected through the
actual affine composition. Its value distribution is
exactly the relative posterior in the finite estimate. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Survey
open Transfer Lags

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t : ℕ} {S : Finset ℕ} (a : Survey p f c τ (t*b) S)

def image (η : ℝ) (n : ℕ) (x : Path A) (i : ℕ) :=
  Affine.projected f c b t (a.wordLaw η n x i)

theorem images (η : ℝ) (n : ℕ) (x : Path A) {i : ℕ} (hi : i ∈ S) :
    a.image η n x i = a.view.draw a.laws η n a.joint (a.pick i) (a.read x) := by
  let z := Kernel.sample a.joint ((a.frames.data a.laws η n (a.pick i)).atPoint (a.read x))
  let v := a.view.value a.laws (a.pick i)
  let u (y : Samples a.laws) := Affine.point f c (t*b)
    (extend (a.word i (Rectangle.value a.laws (a.pick i) y)))
  have eq : u = v := funext fun y => (a.relative i hi _).symm
  change Kernel.push z u = Kernel.push z v
  rw [eq]

theorem valid (η : ℝ) (n : ℕ) (x : Path A) {i : ℕ} (hi : i ∈ S) :
    (Odds.loss K).gauge.valid (a.image η n x i) := by
  rw [a.images η n x hi]
  exact fun j => a.unit i hi ((Kernel.sample a.joint
    ((a.frames.data a.laws η n (a.pick i)).atPoint (a.read x))).value j)

theorem information (η : ℝ) (n : ℕ) (x : Path A) :
    ∑ i ∈ S, (a.image η n x i).information =
      ∑ i ∈ a.tests, (a.view.draw a.laws η n a.joint i (a.read x)).information := by
  rw [tests,sum_image a.distinct]
  exact sum_congr rfl fun i hi => congrArg Law.information (a.images η n x hi)

theorem dispersion (η : ℝ) (n l : ℕ) (x : Path A) :
    ∑ i ∈ S, (Odds.loss K).gauge.tail (a.image η n x i)
        (translated (a.mask η n l x) (tick τ x i)) =
      ∑ i ∈ a.tests, a.view.tail a.laws η n a.joint l i (a.read x) := by
  rw [tests,sum_image a.distinct]
  refine sum_congr rfl fun i hi => ?_
  rw [a.images η n x hi,View.tail,View.mask,a.clock i hi]
  rfl

end CutOverlaps.Dictionary.Survey
