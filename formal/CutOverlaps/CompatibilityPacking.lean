import CutOverlaps.HeavyNeighbors
import CutOverlaps.GridChildren
import CutOverlaps.AngleAcceptance

/-! For the false proposal, only two geometric facts are now needed.
Every compatible input is nearby, and in each fine cell it allows
few derivative cells. The union over all heavy children and levels
is accounted for here. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Angles
open Components Phase

variable {A I : Type*} [MeasurableSpace A] [Nonempty A] [Fintype I]
    {b m l k M L C Q : ℕ} {p : Process A} {c : ℕ → ℤ} {E : Set (Path A)}
    {β θ t ε : ℝ} {s : Draw p c k E m l β} {d : Coding A I}
    {u v : Word A b} {H : Word A m} {level : Word A l → ℕ}

structure Packing (label : Cells (Word A l)) (angle : Path A → Cells (Word A l))
    (d : Coding A I)
    (θ : ℝ) (M : ℕ) (u : Word A b) (H : Word A m) (v : Word A b)
    (level : Word A l → ℕ) (L C Q : ℕ) : Prop where
  nearby : ∀ y G z, frame u H (G,z) ∈ (d.cell θ M).atPoint (frame v H (G,y)) →
    d.within y z (C * period (level G))
  fiber : ∀ y g j U, ∃ T : Finset (Set (Word A l)), T.card ≤ Q ∧
    ∀ G ∈ label.atPoint g, level G = j →
      ∀ z, (d.cell 0 (j+L)).atPoint z = U →
        frame u H (G,z) ∈ (d.cell θ M).atPoint (frame v H (G,y)) →
        (angle y).atPoint G ∈ T

theorem Packing.lists (h : Packing s.screen.label s.screen.angle d θ M u H v level L C Q)
    (profile : Profile p d L t β) (pos : 0 < t) (V : Finset ℕ)
    (levels : ∀ G, level G ∈ V)
    (cost : V.card * (boxes I C * (Q:ℝ)) * tolerance s.screen.t ≤ ε * tolerance t) :
    s.ListedCells d θ M u H (profile.children pos level) v ε := by
  intro y g
  choose U count all using fun j => heavy_near p d j L C y t
  choose T few fiber using h.fiber y g
  let pooled (j : ℕ) := (U j).biUnion (T j)
  have bound (j : ℕ) : (pooled j).card * tolerance t ≤ boxes I C * (Q:ℝ) := by
    have per (W) (_ : W ∈ U j) : (T j W).card * tolerance t ≤ Q * tolerance t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (few j W)) (tolerance_pos _).le
    refine (list_cost (U j) (T j) (tolerance_pos _).le per).trans ?_
    rw [mul_comm (Q:ℝ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (count j) (Nat.cast_nonneg _)
  refine ⟨V.biUnion pooled,?_,?_⟩
  · have total := list_cost V pooled (tolerance_pos _).le (fun j _ => bound j)
    apply le_of_mul_le_mul_right _ (tolerance_pos t)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right total (tolerance_pos _).le).trans cost
  intro G label z hz same
  have near := h.nearby y G z same
  have inU := all (level G) z hz near
  exact Finset.mem_biUnion.mpr ⟨level G,levels G,Finset.mem_biUnion.mpr
    ⟨_,inU,fiber _ _ G label rfl z rfl same⟩⟩

end CutOverlaps.Angles
