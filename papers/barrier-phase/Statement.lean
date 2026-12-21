import BarrierPhase

/-!
Independent statements for the infinite random tree. Both estimates
are stated on explicit events in the product of the family laws.
There is no assumed estimate for a comparison function or for a
finite-horizon survival probability.
-/

namespace BarrierPhaseStatements

open BarrierPhase Real

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (F : Family Ω ι)

example (δ : ℝ) : MeasurableSet
    {t : Tree Ω ι | ∃ a : ℕ → ι, ∀ n : ℕ,
      F.a (t (Family.word a n)) (a n) = 1 ∧
      (∑ j ∈ Finset.range n, F.d (t (Family.word a j)) (a j)) ≤ n*δ} :=
  F.alive_measurable δ

example (δ : ℝ) :
    (F.P.tree ι).real (F.alive δ) = sInf (Set.range fun n ↦ F.val δ n 0) :=
  F.actual_survival δ

example :
    ∃ k K η : ℝ, 0 < k ∧ 0 < K ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      k*exp (-√(F.step.C/δ)) ≤ (F.P.tree ι).real (F.alive δ) ∧
      (F.P.tree ι).real (F.alive δ) ≤ K*exp (-√(F.step.C/δ)) :=
  F.linear_barrier

example :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      0 < (F.P.tree ι).real (F.alive δ) ∧
      |log ((F.P.tree ι).real (F.alive δ)) +
        √((π^2/2 * (∑ j : Ω × ι,
          F.P.p j.1*F.a j.1 j.2*exp (-(F.d j.1 j.2))*F.d j.1 j.2^2))/δ)| ≤ A :=
  F.linear_log_error

example :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      0 < (Twins.law.tree (Fin 2)).real (Twins.family.alive δ) ∧
      |log ((Twins.law.tree (Fin 2)).real (Twins.family.alive δ)) +
        √((π^2/2*(log 2)^2)/δ)| ≤ A :=
  Twins.actual

end BarrierPhaseStatements

namespace BarrierPhaseComparisons

open BarrierPhase Real Filter Set Topology

example {κ : Type*} [Fintype κ] [DecidableEq κ] (p q : κ → ℝ)
    (hp : Valid p) (hq : Valid q) (hle : ∀ i, q i ≤ p i) :
    selected Finset.univ (fun i ↦ p i - q i) (fun j ↦ 1 - p j) ≤ success p - success q ∧
    success p - success q ≤ selected Finset.univ (fun i ↦ p i - q i) (fun j ↦ 1 - q j) :=
  hp.interval hq hle

example {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → ℝ) (hp : Valid p) :
    (∑ i, p i * √(∏ j ∈ Finset.univ.erase i, (1 - p j))) ≤ success p :=
  hp.sqrt_cost

example {t C : ℝ} {V W L : ℝ → ℝ}
    (hv : 0 < V t) (hw : 0 < W t) (hne : V t ≠ W t)
    (hd : HasDerivAt (V - W) (C / W t ^ 2 - C / V t ^ 2) t)
    (hl : HasDerivAt L (2 * C * L t / W t ^ 3) t) :
    HasDerivAt (fun u ↦ L u / (V u - W u))
      (C * L t * (2 * V t + W t) / (V t ^ 2 * W t ^ 3)) t :=
  WidthFlow.reciprocal hv hw hne hd hl

example {t C c a : ℝ} {U V W h : ℝ → ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (walls : ∀ u ∈ Ici t, 0 < U u ∧ U u < V u ∧ V u < W u ∧ c ≤ U u / W u)
    (dv : ∀ u ∈ Ici t, HasDerivAt (V - U) (C / U u ^ 2 - C / V u ^ 2) u)
    (dw : ∀ u ∈ Ici t, HasDerivAt (W - U) (C / U u ^ 2 - C / W u ^ 2) u)
    (dh : ∀ u ∈ Ici t, HasDerivAt h (2 * C / V u ^ 3 - 2 * C / W u ^ 3) u)
    (hstart : h t = 0) (hend : Tendsto h atTop (𝓝 a))
    (close : Tendsto (fun u ↦ (V u - U u) / (W u - U u)) atTop (𝓝 1)) :
    (1 + c / 4) * (-log ((V t - U t) / (W t - U t))) - 10 / c^2 ≤ a ∧
      a ≤ 2 * (-log ((V t - U t) / (W t - U t))) :=
  WidthFlow.three_widths hC hc walls dv dw dh hstart hend close

end BarrierPhaseComparisons

/-!
The density supplement. The two conclusions start respectively at
the dyadic estimate and at the adjacent interval estimates.
-/
namespace PhaseDensityStatements

open BarrierPhase.Density Real Filter Topology

example {Z : Type*} {N : ℕ} {K κ B : ℝ} {F : ℕ → Z → ℝ}
    (hN : 1 ≤ N) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hpos : ∀ n ≥ N, ∀ z, 0 < F n z)
    (hinit : ∀ z, |log (F N z)| ≤ B)
    (hblock : ∀ n ≥ N, ∀ q, n ≤ q → q ≤ 2 * n → ∀ z,
      |log (F n z / F q z)| ≤ K * (n : ℝ) ^ (-κ)) :
    ∃ A : Z → ℝ, TendstoUniformly F A atTop ∧
      (∀ z, 0 < A z) ∧ ∀ n ≥ N, ∀ z, |F n z - A z| ≤
        exp (logEnvelope N B K κ) * dyadicLoss K κ * (n : ℝ) ^ (-κ) := by
  obtain ⟨A,hlim,helo,hA,_,_,herr⟩ := dyadic_log_limit hN hK hκ hpos hinit hblock
  exact ⟨A,hlim,fun z => helo.trans_le (hA z).1,herr⟩

example {f A lo hi : ℝ} (hf : 0 ≤ f) (hA : 0 < A) (hlo : 0 < lo)
    (hhi : lo ≤ hi)
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k : ℕ, 1 ≤ k → MassWindow f A lo hi η k) :
    f = A :=
  identify_from_masses hf hA hlo hhi h

end PhaseDensityStatements
