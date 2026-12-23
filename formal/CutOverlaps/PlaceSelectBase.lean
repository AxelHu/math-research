import CutOverlaps.PlaceSelectGrid

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {D : Finset Mat} {a b : ℂ}

theorem small_injective (v : Place) (hb : b ≠ 0) (h : v b < v a) :
    Function.Injective (fun i : ℕ => (b/a)^i) := by
  have ha := (v.nonneg b).trans_lt h
  have ht : v (b/a) < 1 := by
    rw [map_div₀, div_lt_one ha]
    exact h
  have pt : 0 < v (b/a) := by
    rw [map_div₀]
    exact div_pos (v.pos hb) ha
  intro m n eq
  have e := congrArg v eq
  simp only [map_pow] at e
  exact (pow_right_strictAnti₀ pt ht).injective e

theorem DensePair.frame (ok : ∀ X ∈ D, Signed X) (h : DensePair D) :
    ∃ E : Finset Mat, D ⊆ E ∧ (∀ X ∈ E, X ∈ words D) ∧ Frame E := by
  obtain ⟨A,ha,B,hb,P,p,a,b,c,d,k⟩ := h
  have ab := mul_ne_zero_iff.mp ((diag_det p d).symm ▸ (Signed.word ok ha).ne)
  have inj : Function.Injective (fun i : ℕ => (b/a)^i) := by
    have hn := (norm_nonneg b).trans_lt c
    intro m n eq
    have e := congrArg (fun z => ‖z‖) eq
    simp only [norm_pow,norm_div] at e
    exact (pow_right_strictAnti₀ (div_pos (norm_pos_iff.mpr ab.2) hn)
      ((div_lt_one hn).mpr c)).injective e
  let u (t : Fin 5 × Fin 5) := A^t.1.val * B * A^t.2.val
  refine ⟨D ∪ Finset.univ.image u, Finset.subset_union_left, ?_, ?_⟩
  · intro X hx
    rcases Finset.mem_union.mp hx with x|x
    · exact Submonoid.subset_closure x
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp x
    exact mul_mem (mul_mem (pow_mem ha _) hb) (pow_mem ha _)
  intro f hf
  obtain ⟨m,n,good⟩ := grid ab.1 inj k (fun i => (f i).comp (sandwich P P⁻¹))
    (fun i => sandwich_ne p (adj_ne p) (hf i))
  refine ⟨u (m,n),Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨_,Finset.mem_univ (m,n),rfl⟩), fun i => ?_⟩
  have e := good i
  rw [← diag_exponents p d, ← diag_exponents p d] at e
  change f i (P * _ * P⁻¹) ≠ 0 at e
  simpa only [mul_assoc, coadj_assoc p, coadj p, mul_one, u] using e

end CutOverlaps.PlaceSelect
