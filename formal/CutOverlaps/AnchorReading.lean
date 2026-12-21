import CutOverlaps.AnchorFailure

/-! Read the image of a fixed coded point. The observation is
a function of the spelling and its spatial labels use exactly
the same coordinates as the original output grid. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles TestGeometry Phase Cells Decision Grid

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] (d : Coding A K)

def sample (n : ℕ) (u x : Path A) := place (block 0 n x) u

omit [Fintype K] in
theorem sample_index (n L : ℕ) (u : Path A) :
    Indexing (words A n) (fun x => d.label 0 L (sample n u x)) := by
  intro x y hit
  simp only [sample,show block 0 n y = block 0 n x from hit]

def reading (n L : ℕ) (u : Path A) := Signal.recording (sample_index d n L u)

theorem at_reading (n L : ℕ) (u x : Path A) :
    (reading d n L u).atPoint x =
      sample n u ⁻¹' (d.cell 0 L).atPoint (sample n u x) := rfl

variable {𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K)

omit [MeasurableSingletonClass A] [Fintype A] [Fintype K] in
theorem sample_value (n : ℕ) (u x : Path A) :
    (s.point (sample n u x):𝕜) = composeMaps g n x (s.point u) := by
  have head : block 0 n (sample n u x) = block 0 n x := by
    rw [sample,place,before_attach,read_extend]
  have tail : s.point (shift n (sample n u x)) = s.point u := by
    apply dist_le_zero.mp
    have eq : s.coding.value (shift n (sample n u x)) = s.coding.value u := by
      refine s.coding.future _ _ fun i hi => ?_
      change place (block 0 n x) u (i+n) = _
      rw [add_comm]
      exact place_at _ _ hi
    have near : s.coding.within (shift n (sample n u x)) u 0 := by
      intro i
      rw [eq,sub_self,abs_zero]
    simpa using s.lower _ _ _ le_rfl near
  rw [←s.image_exact n (sample n u x),tail,maps_agree g n head]

theorem anchor_accuracy {n L : ℕ} {u x y : Path A}
    (hit : y ∈ (reading s.coding n L u).atPoint x) :
    dist (composeMaps g n y (s.point u)) (composeMaps g n x (s.point u)) ≤
      2*period L := by
  rw [←sample_value s,←sample_value s,dist_comm,←Subtype.dist_eq]
  rw [at_reading] at hit
  exact s.lower _ _ _ (period_pos _).le (Coding.within_of_cell hit)

end CutOverlaps.Anchor
