import CutOverlaps.CrossingAccount

/-! Two finite observations of the same path process give the same
expected shortfall when the conditioning atoms and the observed
coordinates agree after pullback. Neither observation need recover
the whole path. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
    (X : F → Space K) (k : ℕ) (δ : ℝ)
variable {G Ω : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype G] (Q : Measure G) [IsProbabilityMeasure Q] (Y : G → Space K)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → F} {g : Ω → G}

theorem shortfall_by_mean (α : ℝ)
    (same : ∀ h : Space K → ℝ, (∫ x, h (X x) ∂P) = ∫ y, h (Y y) ∂Q) :
    shortfall P X k δ α = shortfall Q Y k δ α := by
  have full : H P k X = H Q k Y :=
    price_by_mean P _ Q _ fun h => same (fun x => h ((Natural.grid K).cell k x))
  rw [shortfall,shortfall,depthValue,depthValue,full,loss_by_mean P Q X Y k δ same]

theorem match_posterior (α : ℝ) (C : Cells F) (D : Cells G)
    (mp : MeasurePreserving f μ P) (mq : MeasurePreserving g μ Q)
    (read : ∀ x, X (f x) = Y (g x))
    (cells : ∀ x y, f y ∈ C.atPoint (f x) ↔ g y ∈ D.atPoint (g x)) :
    (∫ x, localShortfall P X k δ α C x ∂P) = ∫ y, localShortfall Q Y k δ α D y ∂Q := by
  rw [←Kernel.transfer mp,←Kernel.transfer mq]
  apply integral_congr_ae
  filter_upwards [mp.quasiMeasurePreserving.ae (Kernel.live C P),
    mq.quasiMeasurePreserving.ae (Kernel.live D Q)] with x hx hy
  have e : f ⁻¹' C.atPoint (f x) = g ⁻¹' D.atPoint (g x) := Set.ext (cells x)
  have m : P.real (C.atPoint (f x)) = Q.real (D.atPoint (g x)) := by
    rw [measureReal_def,measureReal_def,←mp.map_eq,←mq.map_eq,
      Measure.map_apply mp.measurable (C.meas _),Measure.map_apply mq.measurable (D.meas _),e]
  apply shortfall_by_mean
  intro h
  have a : Ledger.avg P C (fun y => h (X y)) (f x) = Ledger.avg Q D (fun y => h (Y y)) (g x) := by
    rw [Ledger.avg,Ledger.avg,Kernel.mean P _ hx,Kernel.mean Q _ hy,m,
      ←Kernel.transfer_on mp,←Kernel.transfer_on mq,e]
    simp only [read]
  rw [Ledger.sample_eq,Ledger.sample_eq] at a
  exact a

end CutOverlaps.Dictionary.Packet
