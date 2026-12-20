import ChainOptima.Positive.Model

/-! Scaling parameters preserves optimality and, for positive
scalars, every positive core. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E α : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace α] [PartialOrder α] (C : Family E α)
    {s : ℝ} {p : E} {T : Finset α}

theorem scale_best (hs : 0 ≤ s) (hp : p ∈ C.cone) (ht : BestChain (C.law p) T) :
    BestChain (C.law (s • p)) T := by
  have hq := C.scale hs hp
  obtain ⟨U,hu⟩ := C.attained hq
  refine (C.best_iff hq).mpr ⟨ht.1,le_antisymm ?_ (C.cost_upper ht.1 _ hq)⟩
  rw [← ((C.best_iff hq).mp hu).2,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ((C.best_iff hp).mp ht).2]
  exact mul_le_mul_of_nonneg_left (C.cost_upper hu.1 _ hp) hs

theorem scale_value (hs : 0 ≤ s) (hp : p ∈ C.cone) : C.value (s • p) = s * C.value p := by
  obtain ⟨U,hu⟩ := C.attained hp
  have hq := C.scale hs hp
  have hb := C.scale_best hs hp hu
  rw [← ((C.best_iff hq).mp hb).2,map_smul,smul_eq_mul,((C.best_iff hp).mp hu).2]

theorem scale_region {g : E →ₗ[ℝ] ℝ} (hs : 0 ≤ s) (hp : p ∈ C.region g) :
    s • p ∈ C.region g := by
  refine ⟨C.scale hs hp.1,?_⟩
  rw [C.scale_value hs hp.1,hp.2,map_smul,smul_eq_mul]

theorem scale_atom (hs : 0 ≤ s) (hp : p ∈ C.cone) (x : α) :
    atom (C.law (s • p)) x = s * atom (C.law p) x := by
  rw [atom,atom,← C.eval (C.scale hs hp),← C.eval hp,map_smul,smul_eq_mul]

theorem scale_core (hs : 0 < s) (hp : p ∈ C.cone) (T : Finset α) :
    positiveCore (atom (C.law (s • p))) T = positiveCore (atom (C.law p)) T := by
  ext x
  simp only [positiveCore,Finset.mem_filter,C.scale_atom hs.le hp,mul_pos_iff_of_pos_left hs]

theorem zero_core (T : Finset α) : positiveCore (atom (C.law 0)) T = ∅ := by
  ext x
  simp only [positiveCore,Finset.mem_filter,atom,← C.eval C.zero,map_zero,lt_self_iff_false,
    and_false,Finset.notMem_empty]

end ChainOptima.Positive.Family
