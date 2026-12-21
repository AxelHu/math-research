import CutOverlaps.PathReadings

noncomputable section

/-! All three bounds as path integrals. Expectations
of the actual finite tests are transported through the
source reading. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Survey
open Transfer Lags

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t : ℕ} {S : Finset ℕ} (a : Survey p f c τ (t*b) S)

def room (n : ℕ) := ∀ x, a.frames.stop (a.frames.marks a.laws x) ≤ n

def ready := ∀ i ∈ a.tests, a.frames.ready a.laws i

def count (η : ℝ) (n : ℕ) := a.frames.count a.laws a.joint η n

def sizeBound (η : ℝ) (n l : ℕ) :=
  a.count η n * ((l + Transfer.width K + 1:ℕ):ℝ)

def tailBound (η : ℝ) (n l : ℕ) :=
  Board.factor K * Frames.reserve a.laws a.joint K η n l S.card

def lowerBound (η : ℝ) (n : ℕ) (δ : ℝ) :=
  (∑ i ∈ a.tests, (price a.joint (a.view.value a.laws i) -
    a.frames.endCost a.laws a.joint i)) - a.frames.budget a.laws a.joint η n δ

def cash (η : ℝ) (n : ℕ) (x : Path A) :=
  ∑ i ∈ S, (a.image η n x i).information

def outside (η : ℝ) (n l : ℕ) (x : Path A) :=
  ∑ i ∈ S, (Odds.loss K).gauge.tail (a.image η n x i) (translated (a.mask η n l x) (tick τ x i))

theorem cash_ok (η : ℝ) (n : ℕ) : Integrable (a.cash η n) p.law := by
  have eq : a.cash η n = fun x =>
      ∑ i ∈ a.tests, (a.view.draw a.laws η n a.joint i (a.read x)).information :=
    funext (a.information η n)
  rw [eq]
  exact Kernel.integrable a.source
    (fun y => ∑ i ∈ a.tests, (a.view.draw a.laws η n a.joint i y).information)

theorem outside_ok (η : ℝ) (n l : ℕ) : Integrable (a.outside η n l) p.law := by
  have eq : a.outside η n l = fun x =>
      ∑ i ∈ a.tests, a.view.tail a.laws η n a.joint l i (a.read x) :=
    funext (a.dispersion η n l)
  rw [eq]
  exact Kernel.integrable a.source
    (fun y => ∑ i ∈ a.tests, a.view.tail a.laws η n a.joint l i y)

theorem amount (η : ℝ) (n l : ℕ) :
    (∫ x, ((a.mask η n l x).card:ℝ) ∂p.law) ≤ a.sizeBound η n l :=
  (Kernel.transfer a.source (fun y => ((a.frames.marked a.laws η n l y).card:ℝ))).trans_le
    (a.frames.enlarged a.laws a.joint η n l)

theorem tail (h : a.ready) {η : ℝ} (hn : 0 ≤ η) {n : ℕ} (rn : a.room n) (l : ℕ) :
    (∫ x, a.outside η n l x ∂p.law) ≤ a.tailBound η n l := by
  simp_rw [outside,a.dispersion]
  rw [Kernel.transfer a.source
    (fun y => ∑ i ∈ a.tests, a.view.tail a.laws η n a.joint l i y)]
  have e := a.view.transfer a.laws a.joint a.marginal rn hn l a.tests h
  rw [a.size] at e
  exact e

theorem gain (h : a.ready) {η δ : ℝ} (hn : 0 ≤ η) {n : ℕ} (rn : a.room n)
    (pos : 0 < δ) (small : δ < 1) :
    a.lowerBound η n δ ≤ ∫ x, a.cash η n x ∂p.law := by
  simp_rw [cash,a.information]
  rw [Kernel.transfer a.source
    (fun y => ∑ i ∈ a.tests, (a.view.draw a.laws η n a.joint i y).information)]
  exact (a.view.resolution a.laws a.joint a.marginal rn hn pos small 0 a.tests h).2.2

end CutOverlaps.Dictionary.Survey
