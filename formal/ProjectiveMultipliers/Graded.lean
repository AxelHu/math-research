import ProjectiveMultipliers.LengthLayers
import ProjectiveMultipliers.Connectors

/-! The exact-length connector table, using a loxodromic witness and
a mixing matrix inside the subgroup of signed words of total length zero. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

private theorem wedge_action (A : Lift) (v w : Vec) :
    wedge (mat A *ᵥ v) (mat A *ᵥ w) = wedge v w := by
  calc
    _ = (mat A).det * wedge v w := by
      simp only [wedge, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [SpecialLinearGroup.det_coe, one_mul]

theorem cyclic_moves (A B : Lift) (v : Vec) :
    moves (A*B) v = moves (B*A) (mat B *ᵥ v) := by
  unfold moves
  rw [← wedge_action B (mat (A*B) *ᵥ v) v]
  simp only [mat, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_assoc]

theorem cyclic_trace (A B : Lift) : traceSq (A*B) = traceSq (B*A) := by
  simp only [traceSq, mat, SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm]

/-- Translation on either side preserves the class of tests. -/
theorem translates_mem (X a b : Lift) (v w : Vec) :
    (fun g => probe X v w (a*g*b)) ∈ testSpace entries barEntries := by
  have he : (fun g => probe X v w (a*g*b)) =
      probe (b*X*a) (mat b *ᵥ v) (mat b *ᵥ w) := by
    funext g
    rw [probe, probe, ← mul_assoc X (a*g) b, cyclic_trace _ b, cyclic_moves _ b v,
      cyclic_moves _ b w]
    simp only [mul_assoc]
  rw [he]
  exact probe_mem _ _ _

/-- For every sufficiently large length n there is one list of at most
135 positive words of that exact length, working for every pair X,Y.
This step only needs probe nonvanishing inside the length-zero group. -/
theorem exact_length_of_probe (L : Layers Lift)
    (hprobe : ∀ X : Lift, ∀ {v w : Vec}, v ≠ 0 → w ≠ 0 →
      ∃ g ∈ balanced L, probe X v w g ≠ 0) :
    ∃ N, ∀ n ≥ N, ∃ T : Set Lift, T ⊆ L.level n ∧ T.Finite ∧ T.ncard ≤ 135 ∧
      ∀ X Y : Lift, distinct X Y → ∃ t ∈ T,
        traceSq (X*t) ≠ conj (traceSq (X*t)) ∧ noCommonLine (X*t) (Y*t) := by
  obtain ⟨N,hN⟩ := layer_table L (testSpace entries barEntries)
  obtain ⟨M,hM⟩ := L.full
  refine ⟨N+M,?_⟩
  intro n hn
  obtain ⟨x,hx⟩ := hM n (by omega)
  obtain ⟨T,hT,hfin,hsize,h⟩ := hN n (by omega)
  refine ⟨T,hT,hfin,hsize.trans (testSpace_bound _ _),?_⟩
  intro X Y hd
  obtain ⟨u,v,hu,hv,hsuff⟩ := test_suffices hd
  obtain ⟨g,hg,hg'⟩ := hprobe (X*x) hu hv
  have he : probe X u v (x*g) ≠ 0 := by simpa only [probe, mul_assoc] using hg'
  obtain ⟨t,ht,ht'⟩ := h (probe X u v) (fun a b => translates_mem X a b u v) ⟨x,hx,g,hg,he⟩
  exact ⟨t,ht,hsuff t ht'⟩

/-- Specialization in an eigenbasis for the length-zero subgroup. -/
theorem exact_length_connectors (L : Layers Lift) (D : Data (balanced L)) :
    ∃ N, ∀ n ≥ N, ∃ T : Set Lift, T ⊆ L.level n ∧ T.Finite ∧ T.ncard ≤ 135 ∧
      ∀ X Y : Lift, distinct X Y → ∃ t ∈ T,
        traceSq (X*t) ≠ conj (traceSq (X*t)) ∧ noCommonLine (X*t) (Y*t) :=
  exact_length_of_probe L (fun X _ _ => group_probe D X)

end ProjectiveMultipliers
