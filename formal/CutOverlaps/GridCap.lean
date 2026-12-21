import CutOverlaps.GridLimit

/-! Bounded coordinates cap the grid-entropy slope at the
number of coordinates, including the full-dimensional endpoint. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [Fintype K]

theorem Coding.grid_upper (d : Coding A K) (p : Process A) :
    ∃ C : ℝ, ∀ L : ℕ, entropyOf p (d.cell 0 L) ≤ (Fintype.card K:ℝ)*L+C := by
  obtain ⟨n,big⟩ := pow_unbounded_of_one_lt d.bound (by norm_num : (1:ℝ) < 2)
  refine ⟨Fintype.card K*((n:ℝ)+3),?_⟩
  intro L
  have cover : Lists (d.cell 0 L) (trivialCells A) (boxes K (2*2^(n+L))) := by
    intro x
    obtain ⟨U,card,_,all⟩ := spatial_cells d L (2*2^(n+L)) x
    refine ⟨U,card,?_⟩
    intro y _
    apply all
    intro i
    have q := (abs_sub _ _).trans (add_le_add (d.bounded x i) (d.bounded y i))
    push_cast
    rw [pow_add,←mul_assoc,mul_assoc _ ((2:ℝ)^L),TestGeometry.cancel_period,mul_one]
    linarith only [q,big]
  have value := cover.price p.law (by unfold boxes; positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul] at value
  exact (value.trans (Presentation.full_price K (n+L))).trans_eq (by push_cast; ring)

namespace Presentation

variable [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem ratio_cap (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I)
    (p : Process A) : s.ratio p ≤ Fintype.card K := by
  obtain ⟨C,upper⟩ := s.coding.grid_upper p
  have v : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have q := (tendsto_const_nhds (x := (Fintype.card K:ℝ))).add (v.const_mul C)
  rw [mul_zero,add_zero] at q
  refine le_of_tendsto_of_tendsto (s.grid_limit d live sub p) q ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := div_le_div_of_nonneg_right (upper n) (Nat.cast_nonneg n)
  rwa [add_div,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0),div_eq_mul_inv C] at h

end Presentation
end CutOverlaps.Phase
