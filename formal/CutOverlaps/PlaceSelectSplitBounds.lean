import CutOverlaps.PlaceSelectSplitStop

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A]
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable (d : Disks.Ground F K D I V i r)
include d

theorem toll_nn : 0 ≤ toll d :=
  div_nonneg (Real.log_nonneg d.data.large) Pressure.log_two_pos.le

theorem nonneg (U : List A) (hx : x ∈ I) : 0 ≤ Shield.cost φ U x :=
  bits_nonneg (norm_nonneg _) (d.slope U (d.base.sys.sub hx)).2

theorem loss_le (U : List A) (hx : x ∈ I) : loss φ I U ≤ Shield.cost φ U x := by
  apply csInf_le _ (mem_image_of_mem _ hx)
  exact ⟨0,by rintro _ ⟨y,hy,rfl⟩; exact nonneg d U hy⟩

theorem le_loss (U : List A) (h : ∀ x ∈ I, t ≤ Shield.cost φ U x) : t ≤ loss φ I U := by
  apply le_csInf ((show I.Nonempty from ⟨_,d.origin⟩).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem loss_nn (U : List A) : 0 ≤ loss φ I U := le_loss d U (fun _ hx => nonneg d U hx)

theorem empty : loss φ I [] = 0 := by
  refine le_antisymm ((loss_le d [] d.origin).trans ?_) (loss_nn d _)
  simp [Shield.cost,RealMultipliers.word,bits]

theorem upper (U : List A) (hx : x ∈ I) : Shield.cost φ U x ≤ charge d U := by
  rw [charge,←sub_le_iff_le_add]
  apply le_loss d
  intro y hy
  have h := (d.derivatives U (d.base.sys.sub hx) (d.base.sys.sub hy)).upper
  have high := Pressure.bits_le (d.large _ (d.base.sys.sub hy)) h
  rw [Pressure.bits_mul (zero_lt_one.trans_le d.data.large) (d.large _ (d.base.sys.sub hx))] at high
  unfold Shield.cost bits toll Pressure.bits at *
  simp only [neg_div]
  linarith only [high]

theorem cost_lower (U W : List A) : loss φ I U + loss φ I W ≤ loss φ I (U++W) := by
  apply le_loss d
  intro x hx
  rw [Shield.cost_append d.base _ _ hx]
  exact add_le_add (loss_le d _ (d.stays W hx)) (loss_le d _ hx)

theorem cost_upper (U W : List A) : loss φ I (U++W) ≤ loss φ I U + loss φ I W + toll d := by
  rw [add_right_comm,←sub_le_iff_le_add']
  apply le_loss d
  intro x hx
  have h := loss_le d (U++W) hx
  rw [Shield.cost_append d.base _ _ hx] at h
  have up := upper d U (d.stays W hx)
  unfold charge at up
  linarith only [h,up]

theorem charge_join (U W : List A) : charge d (U++W) ≤ charge d U + charge d W := by
  unfold charge
  linarith only [cost_upper d U W]

theorem slope (U : List A) (hx : x ∈ I) :
    tolerance (charge d U) ≤ ‖deriv (run U) x‖ ∧
      ‖deriv (run U) x‖ ≤ tolerance (loss φ I U) := by
  rw [←Lens.modulus d U hx]
  exact ⟨tolerance_anti (upper d U hx),tolerance_anti (loss_le d U hx)⟩

end Split

end CutOverlaps.History.Sets
