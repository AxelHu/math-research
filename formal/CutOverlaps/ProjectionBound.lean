import CutOverlaps.ProjectionTime

/-! A finite bound linear in the true spelling size. The multiplier
price and the total correlation coefficient can grow with k. The
coefficient multiplying the total number of starts does not. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Packet Lags

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)

variable (θ : K → Fin 3) (k : ℕ) (δ α : ℝ)

def baseRate (K : Type*) [Fintype K] := Window.fixed K + 2 + quoteSlack K
def edgeRate (K : Type*) [Fintype K] (k : ℕ) (α : ℝ) := levelSlack K + α*k*k
def switchRate (K : Type*) [Fintype K] (k : ℕ) (δ : ℝ) :=
  (2*(Tariff.limit K k)^2+(capScore K k δ)^2)*k*Real.log 2

def flatRate (p : Process A) :=
  baseRate K * (r.hi+1) + levelSlack K*r.hi + movementRate K*(Information.sourceRate p+1)

theorem baseRate_positive : 0 < baseRate K := by
  have h := Tariff.dim_nn (K := K)
  unfold baseRate Window.fixed quoteSlack Tariff.width
  positivity

theorem switchRate_nn : 0 ≤ switchRate K k δ :=
  mul_nonneg (by positivity) log_two_pos.le

theorem sidePrice_nn : 0 ≤ sidePrice K k δ :=
  mul_nonneg (by positivity) log_two_pos.le

theorem finite_projection
    (W : ∀ j, a.RowFiltration s c (a.laws hp) θ j)
    (norm : normalized s c) (ha : 0 ≤ α) (hk : 0 < k) (hd : 0 ≤ δ) :
    Ledger.total (a.joint hp) (r.horizon N) (a.stage s c (a.laws hp) θ k δ) ≤
      a.geometricBill r c (a.laws hp) θ k δ (a.joint hp) α W +
      baseRate K * r.horizon N + levelSlack K*r.hi*N +
      movementRate K*Frames.separate (a.laws hp) +
      k*(Natural.charge s c p N - (α*Natural.chi p s)*N) +
      m*edgeRate K k α +
      sidePrice K k δ * a.sideEntropy s c (a.laws hp) (a.joint hp) +
      switchRate K k δ*(Frames.separate (a.laws hp)-price (a.joint hp) id) := by
  have e := a.stage_budget r c (a.laws hp) θ k δ (a.joint hp) α W (a.marginal hp) hk hd
  have b := a.end_ledger s c θ k hp norm (r.horizon N) hk
  have v := mul_le_mul_of_nonneg_left (a.true_starts r c hp k)
    (show 0 ≤ α*k by positivity)
  have up := mul_le_mul_of_nonneg_left (endpoint_price c p s N) (Nat.cast_nonneg k)
  unfold Window.risk Frames.excess at b
  unfold Frames.excess at e
  unfold baseRate movementRate edgeRate switchRate
  linarith only [e,b,v,up]

end CutOverlaps.Dictionary.Layout
