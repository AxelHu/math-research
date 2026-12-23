import CutOverlaps.HistorySetsEntropy
import CutOverlaps.StepComplex
import CutOverlaps.PairAxisResult

/-! A pointwise sufficient condition on a Bernoulli letter law.
The mean exponent is positive, though the individual logarithms
may have either sign. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open Components TestGeometry
open MeasureTheory hiding cylinder
open scoped ENNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A] (ν : Measure A)
    [IsProbabilityMeasure ν] (pos : ∀ i, 0 < ν.real {i})

theorem Shape.source (F : OpenFamily Ω f) (sh : Shape Ω f D) (p : Process A)
    (hp : p.Positive) : SourceConclusion Ω f p D := by
  rcases sh with ⟨rfl,curve⟩ | ⟨rfl,nr⟩
  · exact Curve.source F curve p hp
  exact nonreal_plane F nr p hp

theorem smaller_cost {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (small : p ≤ q^s) :
    s * CutOverlaps.bits q ≤ CutOverlaps.bits p := by
  have lower := DistinctPressure.Pressure.bits_le hp small
  rw [DistinctPressure.Pressure.bits_rpow hq] at lower
  simp only [CutOverlaps.bits,neg_div,mul_neg,neg_le_neg_iff]
  exact lower

include pos in
theorem Free.lower (F : OpenFamily Ω f) (sh : Shape Ω f D) (free : Free Ω f)
    (ho : o ∈ Ω) (cap : s ≤ D)
    (small : ∀ i, ∀ z ∈ attractor f o, ν.real {i} ≤ ‖deriv (f i) z‖^s) :
    ENNReal.ofReal s ≤ dimH (attractor f o) := by
  let p := Line.bernoulli ν
  obtain ⟨_,meas,_,exponent,R,lim,dim⟩ :=
    sh.source F p (Line.bernoulli_positive ν pos) o ho
  have int : Integrable (originalSpeed f o) p.law := by
    by_contra no
    exact exponent.ne' (integral_undef no)
  have bound : s * originalExponent f o p ≤ R := by
    rw [tendsto_nhds_unique lim (Free.rate ν pos free),originalExponent,←integral_const_mul]
    apply integral_mono (int.const_mul s) (paid ν)
    intro w
    let z := codingPoint f o (shift 1 w)
    exact smaller_cost (pos (w 0))
      (norm_pos_iff.mpr (F.regular (w 0) z (inside F ho (mem_range_self _))))
      (small (w 0) z (mem_range_self _))
  have full : p.law.map (codingPoint f o) (attractor f o) ≠ 0 := by
    have closed := (Sets.compact F ho).isClosed
    rw [Measure.map_apply meas closed.measurableSet,
      show codingPoint f o ⁻¹' attractor f o = univ from
        eq_univ_of_forall (fun w => mem_range_self w),measure_univ]
    exact one_ne_zero
  exact (ENNReal.ofReal_le_ofReal (le_min cap ((le_div_iff₀ exponent).mpr bound))).trans
    (dim.positive _ full)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Free.distribution (F : OpenFamily Ω f) (sh : Shape Ω f D) (free : Free Ω f)
    (ho : o ∈ Ω) (cap : s ≤ D) (w : A → ℝ)
    (hp : ∀ i, 0 < w i) (total : ∑ i, w i = 1)
    (small : ∀ i, ∀ z ∈ attractor f o, w i ≤ ‖deriv (f i) z‖^s) :
    ENNReal.ofReal s ≤ dimH (attractor f o) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  haveI := Line.Iid.probability_law w hp total
  have atom := Line.Iid.letter w hp
  exact Free.lower (Line.Iid.law w) (fun i => (hp i).trans_eq (atom i).symm) F sh free ho cap
    (fun i z hz => (atom i).trans_le (small i z hz))

end CutOverlaps.History.Sets
