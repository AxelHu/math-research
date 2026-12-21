import CutOverlaps.SignalAffineGain

/-! A uniform small-list bound at either end of a word.
The exceptional mass is charged the full size of a grid.
No boundary regularity of the projected measure is needed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase.Coding
open Components Angles Cells Presentation

variable {A K : Type*} [MeasurableSpace A] [Fintype K] [Nonempty A]
    (d : Coding A K) {B : Set (Path A)} {P : Cells (Path A)} {i L : ℕ}

def shortOn (B : Set (Path A)) (P : Cells (Path A)) (i L : ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ P.atPoint x, ∀ j,
    |d.value (shift i x) j - d.value (shift i y) j| ≤ period L

theorem small_grid (p : Process A) (mB : MeasurableSet B) (near : d.shortOn B P i L) :
    entropy p.law B (Grid.moved (d.cell 0 L) i) P ≤
      p.law.real B * bits (1/(boxes K 1:ℝ)) := by
  apply price_on p.law mB (by unfold boxes; positivity)
  intro x hx
  obtain ⟨t,c,_,cover⟩ := spatial_cells d L 1 (shift i x)
  refine ⟨t.image (fun U => shift i ⁻¹' U),Finset.card_image_le.trans c,?_⟩
  intro y hy
  refine Finset.mem_image.mpr ⟨_,cover (shift i y) ?_,rfl⟩
  simpa only [Nat.cast_one,one_mul] using near x hx y hy

omit [Nonempty A] in
theorem global_grid {j : ℕ} (big : d.bound < (2:ℝ)^j) (P : Cells (Path A)) (i L : ℕ) :
    Lists (Grid.moved (d.cell 0 L) i) P (boxes K (2*2^(j+L))) := by
  intro x
  obtain ⟨t,c,_,cover⟩ := spatial_cells d L (2*2^(j+L)) (shift i x)
  refine ⟨t.image (fun U => shift i ⁻¹' U),Finset.card_image_le.trans c,?_⟩
  intro y _
  refine Finset.mem_image.mpr ⟨_,cover (shift i y) ?_,rfl⟩
  intro a
  have q := (abs_sub _ _).trans (add_le_add (d.bounded (shift i x) a) (d.bounded (shift i y) a))
  push_cast
  rw [pow_add,←mul_assoc,mul_assoc _ ((2:ℝ)^L),TestGeometry.cancel_period,mul_one]
  linarith only [q,big]

theorem local_price (p : Process A) {j : ℕ} (big : d.bound < (2:ℝ)^j)
    (mB : MeasurableSet B) (near : d.shortOn B P i L) :
    entropy p.law univ (Grid.moved (d.cell 0 L) i) P ≤
      listCost K + p.law.real Bᶜ * (Fintype.card K*((j:ℝ)+L+3)) := by
  have low := (d.small_grid p mB near).trans
    (mul_le_of_le_one_left (Grid.list_price_nonneg (by unfold boxes; positivity))
      ((measureReal_mono (μ := p.law) (subset_univ B)).trans_eq probReal_univ))
  have high := ((d.global_grid big P i L).price p.law (by unfold boxes; positivity) mB.compl).trans
    (mul_le_mul_of_nonneg_left (full_price K (j+L)) measureReal_nonneg)
  rw [Nat.cast_add] at high
  let X := Grid.moved (d.cell 0 L) i
  have reveal := Cells.reveal p.law mB X P (P.pair X) (P.fst X) (P.snd X)
  have binary := binary_bound p.law _ P (flag_size mB)
  rw [probReal_univ] at binary
  have nn := entropy_nonneg p.law MeasurableSet.univ (flag B mB) (P.pair X)
  unfold listCost
  dsimp only [X] at reveal binary nn
  linarith only [low,high,reveal,binary,nn]

end CutOverlaps.Phase.Coding
