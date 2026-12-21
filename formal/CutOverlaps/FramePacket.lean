import CutOverlaps.PacketPhysical

/-! The probability in the packet estimate is the original
conditional probability of the frame's future expensive event. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open Transfer MeasureTheory Cells Packet
variable {E L K : Type*} [Fintype K] {m : ℕ}
    (w : Frames E L K m) (p : Fin m → Law E) (θ : K → Fin 3)
    (t : ℕ) (x : Samples p) (S : Finset (Fin m))

theorem literal_history :
    (w.history p θ t).atPoint x = (panel p w.mark (w.field p x) θ t).atPoint x := by
  rw [w.shape]
  ext y
  exact ⟨fun h => funext fun i => h i,fun h i => congrFun h i⟩

theorem history_live : 0 < (Narrow.copies p).real ((w.history p θ t).atPoint x) := by
  rw [w.literal_history p θ t x,panel_eq]
  exact rows_live _ _ _

def priceChance (n : ℕ) (η : ℝ) :=
  (Narrow.copies p).real ((w.history p θ t).atPoint x ∩ (w.gate p θ η n)ᶜ) /
    (Narrow.copies p).real ((w.history p θ t).atPoint x)

theorem match_rate {n : ℕ} (active : ∀ i, w.active p n i x ↔ i ∈ S)
    {y : Samples p} (hy : y ∈ (w.history p θ t).atPoint x) :
    ∑ i, w.rate p θ n i y = traceAt p w.mark (w.field p x) θ S n y := by
  have eq := w.same p θ hy
  have a (i : Fin m) : w.active p n i y ↔ i ∈ S := by
    rw [←active,Frames.active,Frames.active,eq]
  have b : w.field p y = w.field p x := by unfold Frames.field; rw [eq]
  rw [traceAt]
  simp only [Frames.rate,a,b,Rectangle.value]
  rw [←sum_filter]
  simp

theorem match_chance {n : ℕ} (act : ∀ i, w.active p n i x ↔ i ∈ S) (η : ℝ) :
    Packet.chance p w.mark (w.field p x) θ t x S n η = w.priceChance p θ t x n η := by
  rw [Packet.chance,priceChance,←w.literal_history]
  have eq : (w.history p θ t).atPoint x ∩ eventAt p w.mark (w.field p x) θ S n η =
      (w.history p θ t).atPoint x ∩ (w.gate p θ η n)ᶜ := by
    ext y
    by_cases h : y ∈ (w.history p θ t).atPoint x
    · simp only [Set.mem_inter_iff,h,true_and,eventAt,Set.mem_setOf_eq,Set.mem_compl_iff,
        Frames.gate,not_lt,w.match_rate p θ t x S act h]
    simp only [Set.mem_inter_iff,h,false_and]
  rw [eq]

end CutOverlaps.Dictionary.Frames
