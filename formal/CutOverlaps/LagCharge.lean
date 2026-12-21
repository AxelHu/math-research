import CutOverlaps.LagCrowd

/-! The integrated error term depends on the path and
the sampled positions only. It is valid simultaneously
for every exceptional set, also chosen with extra data. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags.Profile

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [Fintype Ω] {n N K m : ℕ} (p : Process A) (b : Profile A n) {τ : A → ℝ}
    {L D η : ℝ}

def charge (τ : A → ℝ) (S : Finset ℕ) (L : ℝ) (x : Path A) :=
  ∑ i ∈ S, debt S n L (b.pair τ x) i

theorem integrable_charge (τ : A → ℝ) (S : Finset ℕ) (pl : 0 < L) :
    Integrable (b.charge τ S L) p.law :=
  integrable_finset_sum S (fun i _ => b.integrable_debt τ p.law S pl i)

theorem mean_charge (q : Schedule Ω N n m) (pos : 0 < n) (scale : Pace τ K)
    (pl : 0 < L) (large : 0 ≤ D)
    (all : ∀ S : Finset ℕ, (∫ x, b.charge τ S L x ∂p.law) ≤
      D/L * crowd S (b.cost_mean p τ) + (S.card:ℝ)*(η*n)) :
    (∑ u, q.prob u * ∫ x, b.charge τ (q.starts u) L x ∂p.law) ≤
      D/L * ((m:ℝ)*n + N*((K:ℝ)+1)) + (m:ℝ)*(η*n) := by
  have each (u) := mul_le_mul_of_nonneg_left (all (q.starts u)) (q.nn u)
  refine (sum_le_sum fun u _ => each u).trans ?_
  simp_rw [q.size,mul_add (q.prob _),mul_left_comm (q.prob _) (D/L)]
  rw [sum_add_distrib,←sum_mul,q.total,one_mul,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (b.mean p q pos scale) (div_nonneg large pl.le))
    le_rfl

end CutOverlaps.Lags.Profile
