import MultiplicativeConvolutions.UniformAnalyticJet

/-! Finite certificates when the nonzero test may depend on a point of
a compact parameter set. The test index set need not be countable. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactUniformNonzeroTests
open Set Finset

theorem compact_finite_nonzero_tests {X A : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (F : A→X→ℝ)
    (hC : ∀ i,Continuous (F i)) (hN : ∀ x∈K,∃ i,F i x≠0) :
    ∃ G : Finset A,∃ c : ℝ,0<c ∧ ∀ x∈K,∃ i∈G,c≤|F i x| := by
  classical
  let U (p : A×ℕ) := {x : X | 1/((p.2:ℝ)+1)< |F p.1 x|}
  have hOpen (i : A×ℕ) : IsOpen (U i) := isOpen_lt continuous_const (hC i.1).abs
  have hCov : K⊆⋃ i,U i := by
    intro x hx
    obtain ⟨i,hi⟩ := hN x hx
    have he : 0< |F i x| := abs_pos.mpr hi
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ |F i x|)
    refine mem_iUnion.mpr ⟨(i,k),?_⟩
    change 1/((k:ℝ)+1)< |F i x|
    have H := (div_lt_iff₀ he).mp hk
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [H,he])
  obtain ⟨D,hD⟩ := hK.elim_finite_subcover U hOpen hCov
  let B := D.sup Prod.snd
  refine ⟨D.image Prod.fst,1/((B:ℝ)+1),by positivity,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hD hx)
  obtain ⟨hID,hxU⟩ := mem_iUnion.mp hi
  have hi₂ : i.2≤B := Finset.le_sup hID
  have hB : (i.2:ℝ)+1≤(B:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hi₂
  exact ⟨i.1,Finset.mem_image.mpr ⟨i,hID,rfl⟩,
    (one_div_le_one_div_of_le (by positivity) hB).trans hxU.le⟩

end MultiplicativeConvolutions.CompactUniformNonzeroTests
