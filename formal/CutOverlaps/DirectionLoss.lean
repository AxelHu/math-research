import CutOverlaps.ActualGain

/-! The least nonnegative error is taken over all unit normals on
each fixed law. A direction is never chosen separately for every
point of that law. The zero alternative also handles dimension zero. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer

variable {F K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
  [Fintype F] [Fintype K] (P : Measure F) [IsProbabilityMeasure P]
  (X : F → Space K) (k : ℕ) (δ : ℝ)

def claims := insert (0:ℝ) ((fun u => H P k X + 2*δ*k - k -
  H P k (fun x => project u (X x))) '' {u : Space K | ‖u‖ = 1})

def directionLoss := sSup (claims P X k δ)

theorem claims_bounded : BddAbove (claims P X k δ) := by
  refine ⟨max 0 (H P k X + 2*δ*k - k),?_⟩
  rintro v (e|⟨u,_,rfl⟩)
  · exact e ▸ le_max_left _ _
  refine (sub_le_self _ ?_).trans (le_max_right _ _)
  exact Cells.entropy_nonneg P MeasurableSet.univ _ _

theorem loss_gap : gap P X k δ (directionLoss P X k δ) := by
  have up {a : ℝ} (h : a ∈ claims P X k δ) := le_csSup (claims_bounded P X k δ) h
  constructor
  · exact up (show 0 ∈ claims P X k δ from Set.mem_insert _ _)
  intro u hu
  have z : H P k X + 2*δ*k - k - H P k (fun x => project u (X x)) ≤ directionLoss P X k δ :=
    up (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩)
  linarith only [z]

theorem loss_le {e : ℝ} (h : gap P X k δ e) : directionLoss P X k δ ≤ e := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro v (hx|⟨u,hu,rfl⟩)
  · exact hx ▸ h.1
  linarith only [h.2 u hu]

theorem loss_nn : 0 ≤ directionLoss P X k δ := (loss_gap P X k δ).1

theorem loss_congr {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype G] (Q : Measure G) [IsProbabilityMeasure Q] (Y : G → Space K)
    (full : H P k X = H Q k Y)
    (directions : ∀ u, H P k (fun x => project u (X x)) =
      H Q k (fun y => project u (Y y))) :
    directionLoss P X k δ = directionLoss Q Y k δ := by
  simp only [directionLoss,claims,full,directions]

def cellLoss (h : ℕ) (x : F) :=
  directionLoss (current P X h x).mass (currentCell P X h x) k δ

theorem quoted_gap (h : ℕ) :
    current_gap P X h k δ (cellLoss P X k δ h) :=
  fun _ _ => loss_gap _ _ _ _

end CutOverlaps.Dictionary.Packet
