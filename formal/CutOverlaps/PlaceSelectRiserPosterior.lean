import CutOverlaps.PlaceSelectRiserRise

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

variable {y : A} {z : ℂ} {w : ℕ → ℕ}

theorem posterior (p : Normal F K D I V i r) (marker : Scan.Frame.Marker φ K y z)
    (pos : 0 < ε) (small : ε < 1/2) (grow : Tendsto w atTop atTop)
    {Y : ℕ → Type} (q : ℕ → Pack A) (cap : ∀ e, (q e).R → Y e)
    (check : ∀ᶠ e in atTop,
      Scan.Prepared (q e) i y N (w e) (clock ε (w e)) (clock ε (w e)) ∧
      ∀ l : ℕ, Scan.Reverse (q e) φ I (cap e) l (T*l*w e) (ε*l*w e))
    (cheap : ∀ C : ℕ, ∀ᶠ e in atTop, Scan.LowCost (q e) φ I (cap e) (C*w e) (ε*w e)) :
    ∀ᶠ e in atTop, Scan.FromLeft (q e) p (cap e) (depth (Layout.first (w e)/2)) ≤
      3*ε*w e := by
  obtain ⟨goes,high,v,long⟩ := times pos small
  obtain ⟨r,ready⟩ := Scan.complete p marker q w cap (δf := ε-ε/5) (δr := ε-ε/5)
    (s := clock ε ∘ w) (h := clock ε ∘ w) (C := T) grow (goes.comp grow)
    (grow.eventually long) (Eventually.of_forall (fun e => high (w e))) (check.mono fun _ h => h.1)
    (show 0 < ε/5 by positivity) (by simpa only [sub_add_cancel] using cheap)
    (by
      simp only [sub_add_cancel]
      intro l _
      exact check.mono fun _ h => h.2 l)
  filter_upwards [ready,grow.eventually (eventually_ge_atTop r)] with e h large
  exact (h _ (half_gate large)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end Riser

end CutOverlaps.History.Sets
