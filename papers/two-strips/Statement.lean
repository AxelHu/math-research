import TwoStrips

/-! Public theorem signatures for Preprint 258. -/

open TwoStrips MeasureTheory Polynomial Real
open scoped Polynomial ENNReal

example {P a d : ℕ} {Ω : Type} [Fintype Ω] (μ : OrbitLaw P (a*P+1) d Ω)
    (ha : 3 ≤ a) (hd : 2 ≤ d) :
    min 1 (log (a : ℝ) / log (2*(d : ℝ))) / (1000000000000*(a : ℝ)^2) ≤ μ.energy :=
  μ.contracting_energy ha hd

example {P e b : ℕ} {Ω : Type} [Fintype Ω] (μ : OrbitLaw P (2*P+1) (e*b) Ω)
    (hd : 0 < e*b) (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (hnot : ¬ e*b ∣ P+1) :
    1 / (4000000000000*log (2*(b : ℝ))) ≤ μ.energy :=
  μ.critical_energy hd he hb hnot

example {e b : ℕ} {Ω : Type} [Fintype Ω] (μ : OrbitLaw 2 3 (e*b) Ω)
    (hd : 2 ≤ e*b) (he : Supported e 5) (hb : b.Coprime 5) :
    1 / (4000000000000*log (2*(b : ℝ))) ≤ μ.energy :=
  μ.two_three_energy hd he hb

example {D P a : ℕ} {μ : Measure ℝ} {ε ρ : ℝ} (ha : 2 ≤ a) {I : Finset ℕ}
    (hd : ∀ d ∈ I, Admissible P a d ∧ d ≤ D)
    (hP : PreservesArcs μ P) (hQ : PreservesArcs μ (a*P+1))
    (hρ : ((a*P+1 : ℕ) : ℝ)^budget a D * ε ≤ ρ)
    (hsmall : ρ ≤ 1/((a : ℝ)+2)/2) (hsep : 2*ρ*(D : ℝ)^2 ≤ 1) :
    μ (⋃ d ∈ I, rationalArcs d 0 ε) ≤
      budget a D * (ENNReal.ofReal (4*((a : ℝ)+2)^2) *
        ∫⁻ x, ENNReal.ofReal (sqDist x) ∂μ) :=
  neighborhood_energy ha hd hP hQ hρ hsmall hsep

example {r k D : ℕ} {x : ℕ → ℝ} {m : ℤ} {p : ℤ[X]}
    (hr : 0 < r) (hD : 0 < D)
    (hx : GeometricModOne (r+r+k-1) x m)
    (hd : ∃ n : ℤ, (D : ℝ) * x 0 = n)
    (hb : ∀ i < r+r+k-1, |x i| ≤ 1)
    (hp : p.IsPrimitive) (hdeg : p.natDegree ≤ r)
    (hrec : Recurs r k x p.coeff)
    (hhead : (headBlock r x).det ≠ 0) :
    (k : ℝ) * Real.log (complexPoly p).mahlerMeasure ≤
      Real.log D + (r : ℝ) / 2 * Real.log (r+k : ℕ) :=
  finite_log_bound hr hD hx hd hb hp hdeg hrec hhead

#print axioms TwoStrips.OrbitLaw.critical_energy
#print axioms TwoStrips.OrbitLaw.contracting_energy
#print axioms TwoStrips.OrbitLaw.two_three_energy
#print axioms TwoStrips.neighborhood_measure
#print axioms TwoStrips.neighborhood_energy
#print axioms TwoStrips.finite_log_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace TwoStrips.AtomFreeSeries.Check

-- Consumer example: the limit S need not be assumed measurable, and convergence
-- is the usual ordered one rather than unconditional/absolute convergence.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (S : Ω → ℝ) (m : ∀ j, Measurable (X j))
    (i : iIndepFun X μ)
    (c : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X j ω) atTop (𝓝 (S ω)))
    (b : ∀ j t, μ {ω | X j ω = t} ≤ 1 / 2) :
    (∀ a, μ {ω | S ω = a} = 0) ∧
      NoAtoms (μ.map S) ∧ NoAtoms (μ.map (fun ω ↦ (S ω : AddCircle (1 : ℝ)))) :=
  ⟨real_sum_singleton μ X S m i c b,
    real_sum_noAtoms μ X S m i c b, modOne_sum_noAtoms μ X S m i c b⟩

end TwoStrips.AtomFreeSeries.Check

#print axioms TwoStrips.AtomFreeSeries.real_sum_singleton
#print axioms TwoStrips.AtomFreeSeries.aemeasurable_sum
#print axioms TwoStrips.AtomFreeSeries.real_sum_noAtoms
#print axioms TwoStrips.AtomFreeSeries.modOne_noAtoms
#print axioms TwoStrips.AtomFreeSeries.modOne_sum_noAtoms
#print axioms TwoStrips.AtomFreeSeries.tsum_noAtoms

/-! Exact circle statement of the final proposition, including its converse. -/

namespace TwoStrips.CriticalReader

open Filter
open scoped Topology

abbrev Circle := AddCircle (1 : ℝ)

example (P : ℕ) (hP : 2 ≤ P) :
    sInf {e : ℝ | ∃ ν : ProbabilityMeasure Circle,
      (ν : Measure Circle).map (fun z => P • z) = ν ∧
      (ν : Measure Circle).map (fun z => (2*P+1) • z) = ν ∧
      (ν : Measure Circle) {z | (P+1) • z = 0} = 0 ∧
      e = ∫ z : Circle, ‖z‖^2 ∂(ν : Measure Circle)} = 0 ↔
    ∃ σ : ℕ → ProbabilityMeasure Circle,
      (∀ i, (σ i : Measure Circle).map (fun z => P • z) = σ i ∧
        (σ i : Measure Circle).map (fun z => (2*P+1) • z) = σ i ∧
        NoAtoms (σ i : Measure Circle) ∧ (σ i : Measure Circle) ≠ volume) ∧
      Tendsto σ atTop (𝓝 (⟨Measure.dirac (0:Circle),inferInstance⟩ :
        ProbabilityMeasure Circle)) := by
  simpa only [Critical.energies,Critical.admissible,Critical.invariant,Critical.approximation,
    Critical.origin,and_assoc] using Critical.vanishing_iff P hP

#print axioms TwoStrips.Critical.arbitrarily_small
#print axioms TwoStrips.Critical.vanishing_iff

end TwoStrips.CriticalReader
