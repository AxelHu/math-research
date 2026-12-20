import MobiusOverlaps.Splice

/-! Insert a fixed number of independent cuts successively. At
each step the right half is replaced by a fresh sample. Ordered
cut positions give independent consecutive pieces, ending with
an infinite right half. The estimate requires no order condition. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace MobiusOverlaps.Cuts.Process

variable {A ι Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] (p : Process A)

def reference (b : ℕ → ℤ) : ℕ → Measure (Path A)
  | 0 => p.law
  | n+1 => ((reference b n).prod p.law).map (splice (b n))

instance reference_probability (b : ℕ → ℤ) (n : ℕ) :
    IsProbabilityMeasure (p.reference b n) := by
  induction n with
  | zero => exact p.prob
  | succ n ih =>
    rw [reference]
    exact Measure.isProbabilityMeasure_map (measurable_splice (A := A) (b n)).aemeasurable

theorem many_cuts (b : ι → ℕ → ℤ) (k : ℕ) :
    Uniformly (fun _ => p.law) (fun i => p.reference (b i) k) := by
  induction k with
  | zero => exact Uniformly.refl _
  | succ k ih =>
    have a := (ih.independent (fun _ => p.law)).map
      (fun i => measurable_splice (A := A) (b i k))
    exact (p.one_cut (fun i => b i k)).trans a

theorem observed_cuts (b : ι → ℕ → ℤ) (k : ℕ)
    (κ : ι → Kernel (Path A) Y) [∀ i, IsMarkovKernel (κ i)] :
    Uniformly (fun i => p.law.bind (κ i)) (fun i => (p.reference (b i) k).bind (κ i)) :=
  (p.many_cuts b k).kernel κ

theorem transfer_events (b : ι → ℕ → ℤ) (k : ℕ)
    (κ : ι → Kernel (Path A) Y) [∀ i, IsMarkovKernel (κ i)]
    {E : ι → Set Y} (meas : ∀ i, MeasurableSet (E i)) {l : Filter ι}
    (h : Tendsto (fun i => (p.law.bind (κ i)).real (E i)) l (𝓝 0)) :
    Tendsto (fun i => ((p.reference (b i) k).bind (κ i)).real (E i)) l (𝓝 0) := by
  letI : ∀ i, IsProbabilityMeasure (p.law.bind (κ i)) := fun i => markov_probability _
  exact (p.observed_cuts b k κ).tendsto_zero meas h

end MobiusOverlaps.Cuts.Process
