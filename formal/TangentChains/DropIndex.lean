import TangentChains.AdjoinSupport

/-! A supporting combination costs no extra slot. If all original
indices were needed on its zero face, the sum of its coefficients
would be zero. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ} {a : ι → ℝ}
    {g h : E →ₗ[ℝ] ℝ} {s : Finset ι}

theorem drop_index (ha : a ∈ stdSimplex ℝ ι) {z : s → E}
    (he : Columns (fun i : s => F i) z) (hz : ∀ i, average F a (z i) = 0) :
    s.card < Fintype.card ι := by
  have hn : s ≠ Finset.univ := by
    intro hall
    have hv (i : ι) : a i = 0 := by
      let l : s := ⟨i,hall.symm ▸ Finset.mem_univ i⟩
      have hi : F i (z l) = 1 := by simpa using he l l
      have hu := hz l
      rw [average_eval,Finset.sum_eq_single i] at hu
      · rwa [hi,mul_one] at hu
      · intro j hj hj'
        let r : s := ⟨j,hall.symm ▸ hj⟩
        have hlr : l ≠ r := fun h => hj' (congrArg Subtype.val h.symm)
        have hh : F j (z l) = 0 := (he l r).trans (if_neg hlr)
        rw [hh,mul_zero]
      simp
    have hu := ha.2
    simp [hv] at hu
  exact Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hn)

omit [Fintype ι] in
theorem support_maximum {T : E → ℝ}
    (hm : MaximumOn K F R) (hg : g ∈ DualFace K R)
    (hle : ∀ p ∈ K, g p ≤ R p) (hh : h ∈ DualFace K R)
    (hy : ∀ p ∈ sectionPos K g h, ∃ i : s, 0 < F i p)
    (ht : MaximumOn K (adjoin g fun i : s => F i) T) :
    (∀ p ∈ K, g p ≤ T p ∧ T p ≤ R p) ∧ h ∈ DualFace K T := by
  have hb (p) (hp : p ∈ K) : g p ≤ T p ∧ T p ≤ R p := by
    refine ⟨(ht p hp).1 none,?_⟩
    obtain ⟨i,hi⟩ := (ht p hp).2
    rw [← hi]
    cases i with
    | none => exact hle p hp
    | some j => exact (hm p hp).1 j
  refine ⟨hb,?_⟩
  intro p hp
  refine ⟨(hh p hp).1,?_⟩
  intro hz
  have h0 := le_antisymm ((hb p hp).1.trans_eq hz) (hg p hp).1
  rcases (hh p hp).1.eq_or_lt with he|he
  · exact he.symm
  obtain ⟨i,hi⟩ := hy p ⟨hp,he,h0⟩
  exact (hi.not_ge (((ht p hp).1 (some i)).trans_eq hz)).elim

theorem face_eq_of_controls [FiniteDimensional ℝ E] {T : E → ℝ} (hr : ∀ p ∈ K, 0 ≤ T p)
    (hle : ∀ p ∈ K, T p ≤ R p) (hh : h ∈ DualFace K T) (hb : Controls K R h) :
    DualFace K T = DualFace K R := by
  refine Set.Subset.antisymm ?_ (hb.zero fun p hp => (hh p hp).2)
  intro f hf p hp
  exact ⟨(hf p hp).1,fun hz => (hf p hp).2 (le_antisymm ((hle p hp).trans_eq hz) (hr p hp))⟩

end TangentChains.Reduction
