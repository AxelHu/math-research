import CutOverlaps.ProjectionMesh

/-! The least information of a fixed direction, including the identity.
Approximate minimizers are selected per law. No direction depends on a
point subsequently sampled from that law. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
    (X : F → Space K) (k : ℕ) (δ : ℝ)

def bonus (u : Mode K) : ℝ := if u.val = 0 then 2*δ*k else k
def depthValue := H P k X - directionLoss P X k δ
def shortfall (α : ℝ) := max 0 (α*k-depthValue P X k δ)

theorem view_floor (u : Mode K) :
    depthValue P X k δ + 2*δ*k ≤ H P k (fun i => view u (X i)) + bonus k δ u := by
  rw [depthValue,bonus]
  split
  · rename_i e
    simp only [view,project,e,inner_zero_left,zero_smul,sub_zero]
    linarith only [loss_nn P X k δ]
  rename_i h
  exact by
    have b := (loss_gap P X k δ).2 u.val (u.property.resolve_left h)
    unfold view
    linarith only [b]

theorem view_choice :
    ∃ u : Mode K, H P k (fun i => view u (X i)) + bonus k δ u ≤
      depthValue P X k δ + 2*δ*k + 1 := by
  have h : directionLoss P X k δ - 1 < sSup (claims P X k δ) := sub_one_lt _
  obtain ⟨c,(e|⟨u,hu,eq⟩),small⟩ := exists_lt_of_lt_csSup
    (show (claims P X k δ).Nonempty from ⟨0,Set.mem_insert _ _⟩) h
  · refine ⟨⟨0,Or.inl rfl⟩,?_⟩
    simp only [bonus,if_true,view,project,inner_zero_left,zero_smul,sub_zero,depthValue]
    change c = 0 at e
    linarith only [e,small]
  · have ne : u ≠ 0 := by intro h0; simp [h0] at hu
    refine ⟨⟨u,Or.inr hu⟩,?_⟩
    simp only [bonus,if_neg ne,view,depthValue]
    dsimp only at eq
    linarith only [eq,small]

def chosen := (view_choice P X k δ).choose

theorem chosen_price :
    H P k (fun i => view (chosen P X k δ) (X i)) + bonus k δ (chosen P X k δ) ≤
      depthValue P X k δ + 2*δ*k + 1 := (view_choice P X k δ).choose_spec

theorem shortfall_le {α g : ℝ} (nn : 0 ≤ g)
    (full : α*k ≤ H P k X + g)
    (directions : ∀ u : Space K, ‖u‖ = 1 →
      (α-1+2*δ)*k ≤ H P k (fun i => project u (X i)) + g) :
    shortfall P X k δ α ≤ g := by
  refine max_le nn ?_
  have b : directionLoss P X k δ ≤ H P k X + g - α*k := by
    refine loss_le _ _ _ _ ⟨sub_nonneg.mpr full,fun u hu => ?_⟩
    linarith only [directions u hu]
  rw [depthValue]
  linarith only [b]

end CutOverlaps.Dictionary.Packet
