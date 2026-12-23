import CutOverlaps.PlaceSelectRiserRows

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Riser
open Shield Cells Dictionary DistinctPressure DistinctPressure.PacketGain Port

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {B₀ V₀ C L G H R P T c : ℕ} {ε ζ θ β δ a : ℝ}
local notation "run" => RealMultipliers.word φ

theorem below (d : Disks.Ground F K D I V i r) (pos : 0 < ε) (k : ℕ) :
    ∃ a : ℝ, (dimH K).toReal/2 ≤ a ∧ a < (dimH K).toReal ∧
      ((dimH K).toReal-a)*k ≤ ε ∧ Nonempty (Split.Sep d a) := by
  let h := (dimH K).toReal
  have ph : 0 < h := d.base.gap.1
  let u := min (h/2) (ε/(k+1))
  have pu : 0 < u := by unfold u; positivity
  have lo : u ≤ h/2 := min_le_left _ _
  have hi := (le_div_iff₀ (by positivity : (0:ℝ)<k+1)).mp
    (show u ≤ ε/(k+1) from min_le_right _ _)
  obtain ⟨p,_⟩ := Split.alphabet d (Or.inr (show h-u < h from sub_lt_self _ pu))
  exact ⟨h-u,by change h/2 ≤ h-u; linarith,sub_lt_self _ pu,by
    change (h-(h-u))*k ≤ ε
    linarith only [pu,hi],⟨p⟩⟩

end Riser

end CutOverlaps.History.Sets
