import SharpChain.Payments
import SharpChain.PathForm
import SharpChain.FiniteSupport

noncomputable section

namespace SharpChain

open scoped Classical

variable {α : Type*} [PartialOrder α] {V K : Finset α} {r : α → ℕ} {w : α → ℝ}

/-- Combining the actual cut functions with the path estimate. All thresholds are
integrated exactly on a common finite mesh of the masses occurring in V. -/
theorem bound_levels (W : ∀ x ∈ V, Window K x) (hK : LinearSet K)
    (hr : RectRank r) {d : ℕ} (hd : 2 ≤ d) (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ i ∈ Finset.range (d-1), levelMass V r w (i+1))^2 ≤ Path.sharp d *
      ((∑ i ∈ Finset.range (d-1),
        (levelMass V r w (i+1) ^ 2 + levelSquare V r w (i+1))) +
       2 * ∑ i ∈ Finset.range (d-2),
         (adjacent V r w (i+1) + upMass V r w W (i+1) + downMass V r w W (i+2))) := by
  obtain ⟨L, hL⟩ := Mesh.exists_on (V.image w) (by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact hw _)
  have h : ∀ x ∈ V, w x ∈ L.points := fun x hx => by
    rw [hL]
    exact Finset.mem_image_of_mem _ hx
  let H := fun i => height L (cut V r w (i+1))
  let S := fun i => levelMass V r w (i+1)
  have hh : ∀ i, H i ^ 2 ≤ 7/50 := fun _ => (height_bound L _).2
  have hs : ∀ i, 0 ≤ S i := fun _ => Finset.sum_nonneg fun x _ => hw x
  have he : S (d-1) = 0 := by
    have hz : level V r (d-1+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hv, hi⟩ := mem_level.mp hx
      have h' := (hf x hv).2
      omega
    rw [show S (d-1) = levelMass V r w (d-1+1) from rfl, levelMass, hz, Finset.sum_empty]
  apply (Path.path_bound hh hs hd he).trans
  apply mul_le_mul_of_nonneg_left _ (Path.sharp_pos hd).le
  refine add_le_add (Finset.sum_le_sum fun i _ => height_diag h r (i+1)) ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => adjacent_estimate W h hw hK hr (i+1)) (by norm_num)

variable [OrderBot α] [OrderTop α]

/-- Sharp distance estimate on a finite support. The chain returned is an
actual minimizer, using ordered incomparable pairs in the original support.
The ambient order may be infinite. -/
theorem sharp_chain (hr : RectRank r) (hd : 2 ≤ r ⊤) (S : Finset α)
    (hw : ∀ x, 0 ≤ w x) :
    ∃ C : Finset α, C ⊆ S ∧ LinearSet C ∧
      (∀ T : Finset α, T ⊆ S → LinearSet T →
        ∑ z ∈ S \ C, w z ≤ ∑ z ∈ S \ T, w z) ∧
      (∑ z ∈ S \ C, w z)^2 ≤ Path.sharp (r ⊤) * crossMass S S w := by
  obtain ⟨C, V, W, hc, hv, _, hf, hmin, hsum, henergy⟩ :=
    finite_support_geometry hr S hw
  have he : S \ (S ∩ C) = V := by
    rw [hv]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  refine ⟨S ∩ C, Finset.inter_subset_left,
    fun _ _ hx hy => hc (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2, ?_, ?_⟩
  · rwa [he]
  · rw [he, ← hsum]
    exact (bound_levels W hc hr hd hf hw).trans
      (mul_le_mul_of_nonneg_left henergy (Path.sharp_pos hd).le)

end SharpChain
