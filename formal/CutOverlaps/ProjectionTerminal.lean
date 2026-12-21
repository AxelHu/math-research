import CutOverlaps.ProjectionUniform

/-! An intermediate sufficient condition on true conditional
geometries. There is no packet, test threshold, orthogonal choice
or product measure in this condition. -/
noncomputable section
open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Layout Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
open Packet

def TrueShortfall (α δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ {N m : ℕ} {S : Finset ℕ} (a : Layout N n m S), n ≤ N →
      ∀ θ : K → Fin 3, ∃ W : ∀ j, a.RowFiltration s c (a.laws hp) θ j,
        a.geometricBill r c (a.laws hp) θ k δ (a.joint hp) α W ≤ ε*k*N

variable {α δ : ℝ}

theorem TrueShortfall.projection (norm : normalized s c)
    (ha : 0 ≤ α) (exactDim : Ball.Exact (Natural.image r norm p) α)
    (zero : rateOf s p ≤ 0) (hd : 0 ≤ δ)
    (geometry : TrueShortfall hp r c α δ) : SmallProjection hp r c δ := by
  intro γ pos
  let C := 8*(flatRate r p+1) + timeFactor r + 1
  let ε := γ/16
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨k₀,_,big⟩ := Frames.Pace.stretch C (half_pos pos)
  filter_upwards [geometry ε ep,eventually_ge_atTop k₀] with k trueCost enough b bk bd
  subst k
  let L := (maxError K b.k b.δ)^2
  have lpos : 0 < L := pow_pos (zero_lt_one.trans_le (maxError_one _ _ b.margin.le)) _
  have span : 0 < b.span := Nat.add_pos_left (Nat.mul_pos b.blocks b.step) _
  have cap : C ≤ γ/2*b.k := big.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr enough) (half_pos pos).le)
  filter_upwards [trueCost,uniform_projection r c hp norm ha exactDim zero b.step hd zero_lt_one,
    schedule_excess hp span (inv_pos.mpr lpos),eventually_gt_atTop 0] with n paid bill excess pn m pm u θ
  let a := Divide.layout u pm
  let V := m*(n:ℝ)
  have hN : n ≤ 8*n*m := (by omega : n ≤ 8*n).trans (Nat.le_mul_of_pos_right _ pm)
  obtain ⟨W,hw⟩ := paid a hN θ
  have e := bill a hN θ W
  have bnd := mul_le_mul_of_nonneg_left (excess m pm u) lpos.le
  rw [←mul_assoc L L⁻¹,mul_inv_cancel₀ lpos.ne',one_mul] at bnd
  have cst := mul_le_mul_of_nonneg_right cap (show 0 ≤ V by unfold V; positivity)
  have dur := schedule_time r pn pm
  apply (a.projection_price s c (a.laws hp) θ b (a.joint hp) (r.horizon _)
    (a.marginal hp) (a.actual_room s c _ r)).trans
  rw [show γ*b.k*b.q*(m*(n:ℝ)) = b.q*(γ*b.k*(m*(n:ℝ))) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [bd]
  unfold L at bnd
  rw [bd] at bnd
  unfold C V at cst
  unfold ε at hw
  push_cast at e hw
  linarith only [e,hw,bnd,dur,cst]

theorem TrueShortfall.absolute [Nonempty K] (norm : normalized s c)
    (ha : 0 ≤ α) (exactDim : Ball.Exact (Natural.image r norm p) α)
    (zero : rateOf s p ≤ 0) (hd : 0 < δ)
    (geometry : TrueShortfall hp r c α δ) : AbsoluteRare hp r c :=
  SmallProjection.absolute hp r c norm hd
    (TrueShortfall.projection hp r c norm ha exactDim zero hd.le geometry)

end CutOverlaps.Dictionary
