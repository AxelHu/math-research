import CutOverlaps.PathCharges

noncomputable section

/-! Average the measured finite quantities over any
external sampling rule from the delay estimate. The
schedule may choose a different finite tuple at every
offset vector. -/

open MeasureTheory MobiusOverlaps.Cuts Finset
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags

variable {A K Ω : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K] [Fintype Ω]

structure Series (p : Process A) (f : A → AddMonoid.End (Space K))
    (c : A → Space K) (τ : A → ℝ) (b t : ℕ)
    {N m : ℕ} (q : Schedule Ω N (t*b) m) where
  trial : ∀ u, Survey p f c τ (t*b) (q.starts u)
  horizon : ℕ
  room : ∀ u, (trial u).room horizon
  ready : ∀ u, (trial u).ready

namespace Series

variable {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t N m : ℕ} {q : Schedule Ω N (t*b) m}
    (a : Series p f c τ b t q)

def experiment (η : ℝ) (l : ℕ) : Experiment p Ω (Path A) where
  law _ := p.law
  prob _ := inferInstance
  path _ := id
  source _ := MeasurePreserving.id _
  levels u := (a.trial u).mask η a.horizon l
  fibers u := (a.trial u).measurable η a.horizon l
  finite u := (a.trial u).finite η a.horizon l

def query (η : ℝ) (l : ℕ) :
    Affine.Query (a.experiment η l) (Odds.loss K).gauge f c τ b t q where
  source u := (a.trial u).wordLaw η a.horizon
  conditional u _ hi := (a.trial u).posterior η a.horizon l hi
  valid u := ae_of_all _ fun x _ hi => (a.trial u).valid η a.horizon x hi
  receive u := (a.trial u).cash_ok η a.horizon
  spend u := (a.trial u).outside_ok η a.horizon l

def sizeBound (η : ℝ) (l : ℕ) :=
  ∑ u, q.prob u * (a.trial u).sizeBound η a.horizon l

def tailBound (η : ℝ) (l : ℕ) :=
  ∑ u, q.prob u * (a.trial u).tailBound η a.horizon l

def lowerBound (η δ : ℝ) :=
  ∑ u, q.prob u * (a.trial u).lowerBound η a.horizon δ

theorem size (η : ℝ) (l : ℕ) : q.cost (a.experiment η l) ≤ a.sizeBound η l :=
  sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left ((a.trial u).amount η a.horizon l) (q.nn u)

theorem lost {η : ℝ} (hn : 0 ≤ η) (l : ℕ) :
    (a.query η l).lost ≤ a.tailBound η l :=
  sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left ((a.trial u).tail (a.ready u) hn (a.room u) l) (q.nn u)

theorem reward {η δ : ℝ} (hn : 0 ≤ η) (pos : 0 < δ) (small : δ < 1) (l : ℕ) :
    a.lowerBound η δ ≤ (a.query η l).reward :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    ((a.trial u).gain (a.ready u) hn (a.room u) pos small) (q.nn u)

end Series
end CutOverlaps.Dictionary

/-! Exactly five scalar readings of the finite
survey are averaged before applying the asymptotic
hypotheses. The deterministic horizon stays explicit. -/

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Lags

namespace Average

variable {Ω : Type*} [Fintype Ω] {N n m : ℕ} (q : Schedule Ω N n m)

def mean (f : Ω → ℝ) := ∑ u, q.prob u * f u

theorem constant (z : ℝ) : mean q (fun _ => z) = z := by
  rw [mean,←sum_mul,q.total,one_mul]

theorem add (u v : Ω → ℝ) :
    mean q (fun x => u x + v x) = mean q u + mean q v := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (u v : Ω → ℝ) :
    mean q (fun x => u x - v x) = mean q u - mean q v := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem left (r : ℝ) (u : Ω → ℝ) :
    mean q (fun x => r*u x) = r*mean q u := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem right (r : ℝ) (u : Ω → ℝ) :
    mean q (fun x => u x*r) = mean q u*r := by
  simp only [mean,sum_mul,mul_assoc]

end Average
namespace Series

variable {A K Ω : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K] [Fintype Ω]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t N m : ℕ} {q : Schedule Ω N (t*b) m}
    (a : Series p f c τ b t q)

def count (η : ℝ) := Average.mean q fun u => (a.trial u).count η a.horizon

def separate := Average.mean q fun u => Frames.separate (a.trial u).laws

def excess := Average.mean q fun u =>
  Frames.separate (a.trial u).laws - price (a.trial u).joint id

def multipliers := Average.mean q fun u =>
  price (a.trial u).joint ((a.trial u).frames.marks (a.trial u).laws)

def margin := Average.mean q fun u =>
  ∑ i ∈ (a.trial u).tests, (price (a.trial u).joint ((a.trial u).view.value (a.trial u).laws i) -
    (a.trial u).frames.endCost (a.trial u).laws (a.trial u).joint i)

theorem size_formula (η : ℝ) (l : ℕ) :
    a.sizeBound η l = a.count η * ((l+Transfer.width K+1:ℕ):ℝ) :=
  Average.right q _ _

theorem lower_formula (η δ : ℝ) :
    a.lowerBound η δ = a.margin - (a.multipliers +
      ((a.horizon:ℝ)*bits (1-δ) + bits δ * a.count η) + a.excess) := by
  change Average.mean q (fun u => (a.trial u).lowerBound η a.horizon δ) = _
  simp only [Survey.lowerBound,Frames.budget]
  rw [Average.sub,Average.add,Average.add,Average.add,Average.constant,Average.left]
  rfl

end Series
end CutOverlaps.Dictionary
