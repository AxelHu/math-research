import CutOverlaps.PacketDividend

/-! Finite conditional models are determined by their original
point masses. They may use unrelated sample spaces. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {F T L : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]

def localLaw (P : Measure F) (S : Set F) (Q : Measure T) (f : T → F) :=
  ∀ x, Q.real {t | f t = x} = Narrow.weight P S x / P.real S

theorem sample_law (P : Measure F) [IsProbabilityMeasure P] (S : Set F)
    (h : 0 < P.real S) :
    localLaw P S (Kernel.sample P S).mass (Kernel.sample P S).value := by
  intro x
  let q := Kernel.sample P S
  have hq := Kernel.mean P S h (({x} : Set F).indicator (fun _ => (1:ℝ)))
  have e : (∫ y in S, ({x} : Set F).indicator (fun _ => (1:ℝ)) y ∂P) =
      Narrow.weight P S x :=
    integral_indicator_one (measurableSet_singleton x)
  rw [e,Law.mean] at hq
  refine Eq.trans ?_ hq
  rw [←integral_indicator_one (Set.to_countable _).measurableSet,q.integrate]
  exact sum_congr rfl fun _ _ => rfl

variable {P : Measure F} [IsProbabilityMeasure P] {S : Set F}
    {Q : Measure T} [IsProbabilityMeasure Q] {R : Measure L} [IsProbabilityMeasure R]

omit [IsProbabilityMeasure P] in
theorem local_unique {f : T → F} {g : L → F}
    (hf : localLaw P S Q f) (hg : localLaw P S R g) : Q.map f = R.map g := by
  apply Measure.ext_of_singleton
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_finite g) (measurableSet_singleton _)]
  exact (hf x).trans (hg x).symm

omit [IsProbabilityMeasure P] in
theorem local_price {f : T → F} {g : L → F}
    (hf : localLaw P S Q f) (hg : localLaw P S R g) {I : Type*} (Y : F → I) :
    price Q (fun x => Y (f x)) = price R (fun y => Y (g y)) := by
  have a := read_entropy (measurable_of_finite f) Q (label Y) (blank _)
  have b := read_entropy (measurable_of_finite g) R (label Y) (blank _)
  rw [local_unique hf hg] at a
  exact a.trans b.symm

omit [IsProbabilityMeasure P] in
theorem local_increment {f : T → F} {g : L → F}
    (hf : localLaw P S Q f) (hg : localLaw P S R g) {K : Type*} [Fintype K]
    (u k : ℕ) (Y : F → Transfer.Space K) :
    increment Q u k (fun x => Y (f x)) = increment R u k (fun y => Y (g y)) := by
  have e (n : ℕ) : H Q n (fun x => Y (f x)) = H R n (fun x => Y (g x)) :=
    local_price hf hg (fun x => (Natural.grid K).cell n (Y x))
  rw [increment,increment,e,e]

end CutOverlaps.Dictionary.Packet
