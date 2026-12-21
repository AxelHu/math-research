import CutOverlaps.ProjectionBound

/-! First fix the directional margin and depth k. Letting the shortest
spelling grow absorbs all k-dependent prediction and endpoint prices.
The remaining constant in front of N is uniform in k. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Packet Lags

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)


variable {α δ : ℝ} {k : ℕ}

theorem uniform_projection
    (norm : normalized s c) (ha : 0 ≤ α)
    (exactDim : Ball.Exact (Natural.image r norm p) α)
    (zero : rateOf s p ≤ 0) (hk : 0 < k) (hd : 0 ≤ δ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {N m : ℕ} {S : Finset ℕ} (a : Layout N n m S), n ≤ N →
      ∀ θ : K → Fin 3, ∀ W : ∀ j, a.RowFiltration s c (a.laws hp) θ j,
      Ledger.total (a.joint hp) (r.horizon N) (a.stage s c (a.laws hp) θ k δ) ≤
        a.geometricBill r c (a.laws hp) θ k δ (a.joint hp) α W +
        (flatRate r p + ε)*N := by
  let B := (k:ℝ) + sidePrice K k δ + switchRate K k δ + 1
  have hs := sidePrice_nn (K := K) k δ
  have hw := switchRate_nn (K := K) k δ
  have hb : 0 < B := by unfold B; positivity
  let η := ε/B
  have pos : 0 < η := div_pos ep hb
  obtain ⟨n₀,high⟩ := eventually_atTop.1 (Natural.estimate_of_exact hp exactDim η pos)
  filter_upwards [uniform hp pos,RatioMark.cheap zero pos,eventually_ge_atTop n₀,
    eventually_ge_atTop ⌈edgeRate K k α/η⌉₊,eventually_ge_atTop 1]
    with n h marks big cost pn N m S a hN θ W
  have dur : (r.horizon N:ℝ) ≤ (r.hi+1)*N := by
    have obj : (1:ℝ) ≤ N := by exact_mod_cast pn.trans hN
    linarith only [r.upper_bound N,obj]
  have time := mul_le_mul_of_nonneg_left dur (baseRate_positive (K := K)).le
  have movement := mul_le_mul_of_nonneg_left (h a hN).1 (movementRate_nn (K := K))
  have corr := mul_le_mul_of_nonneg_left (h a hN).2 hw
  have side := mul_le_mul_of_nonneg_left (a.side_total s c hp marks) hs
  have term := mul_le_mul_of_nonneg_left (high N (big.trans hN)) (Nat.cast_nonneg k)
  have edge := a.length_cut (edgeRate K k α) pos cost
  have bill : B*η*N = ε*N := by rw [show B*η = ε from mul_div_cancel₀ _ hb.ne']
  apply (a.finite_projection r c hp θ k δ α W norm ha hk hd).trans
  unfold flatRate
  unfold B at bill
  linarith only [time,movement,corr,side,term,edge,bill]

end CutOverlaps.Dictionary.Layout
