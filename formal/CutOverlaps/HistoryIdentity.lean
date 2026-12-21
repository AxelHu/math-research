import CutOverlaps.HistoryRates

/-! Identification of the difference of the two infinite-past
rates with the one-letter projection entropy. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace X] (p : Process A) (Y : Observation (Path A) X)

theorem source_zero : entropyOf p (words A 0) = 0 := by
  have e : score p.law univ (words A 0) (trivialCells A) = fun _ => 0 :=
    funext (zero p (trivialCells A))
  simp [entropyOf,entropy,e]

theorem observed_zero : Y.alone p (words A 0) = 0 :=
  le_antisymm ((Y.alone_le p _).trans_eq (source_zero p)) (Y.alone_nonneg p _)

theorem ordinary_rate :
    Tendsto (fun n : ℕ => entropyOf p (words A n) / n) atTop (𝓝 (sourceRate p)) := by
  have eq (n : ℕ) : (∑ i ∈ Finset.range n, ordinaryCost p i) = entropyOf p (words A n) := by
    induction n with
    | zero => simp [source_zero]
    | succ n ih => rw [Finset.sum_range_succ,ih,ordinary_step]
  exact (source_limit p).cesaro.congr fun n => by rw [eq,div_eq_mul_inv,mul_comm]

end CutOverlaps.Information

namespace CutOverlaps.Phase.Presentation
open Components Information

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (inj : ∀ a, Function.Injective (f a).map) (p : Process A)

include inj in
theorem hidden_step (n : ℕ) :
    (s.observed meas).alone p (words A (n+1)) =
      (s.observed meas).alone p (words A n) + observedCost p (s.observed meas) n := by
  rw [Observation.decompose _ p (Observation.before n),s.first_word meas inj p,
    observed_price]

include inj in
theorem hidden_rate :
    Tendsto (fun n : ℕ => (s.observed meas).alone p (words A n) / n)
      atTop (𝓝 (hiddenRate p (s.observed meas))) := by
  have eq (n : ℕ) : (∑ i ∈ Finset.range n, observedCost p (s.observed meas) i) =
      (s.observed meas).alone p (words A n) := by
    induction n with
    | zero => simp [observed_zero]
    | succ n ih => rw [Finset.sum_range_succ,ih,s.hidden_step meas inj p]
  exact (hidden_limit p _).cesaro.congr fun n => by rw [eq,div_eq_mul_inv,mul_comm]

include inj in
theorem history_identity :
    sourceRate p - hiddenRate p (s.observed meas) = (s.observed meas).projection p := by
  have h := (ordinary_rate p).sub (s.hidden_rate meas inj p)
  simp only [←sub_div] at h
  exact tendsto_nhds_unique h (s.info_limit meas inj p)

end CutOverlaps.Phase.Presentation
