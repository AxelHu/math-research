import CornerPrice

/-! Equal-ratio optimal covers have uniformly separated origins.
A single fixed open cover merges the close pair. For the other pieces
we may go arbitrarily close to the infimum, after the level is given. -/

noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Tent

theorem separation {E : Set ℝ} (hE : IsCompact E) {s : ℝ} (h : 0 < value s E) :
    ∃ c > (0:ℝ), ∀ {I : Type} [Fintype I] (b : I → ℝ) {r : ℝ}, 0 < r →
    (Fintype.card I:ℝ) * r ^ s = 1 →
    (∀ x ∈ E, ∃ i : I, ∃ y ∈ E, x = b i + r*y) →
    ∀ i j : I, i ≠ j → c*r ≤ |b i-b j| := by
  classical
  let m := value s E
  obtain ⟨U,hU,hu⟩ := near hE (show value s E < 2*m by unfold m; linarith)
  obtain ⟨c,hc,hin⟩ := hE.exists_thickening_subset_open U.isOpen_region hU
  refine ⟨c,hc,?_⟩
  intro I inst b r hr hcard hcov i j hne
  by_contra! hclose
  have hq : 0 < r ^ s := Real.rpow_pos_of_pos hr _
  let e := r^s * (2*m - U.cost s)
  have he : 0 < e := mul_pos hq (sub_pos.mpr hu)
  obtain ⟨V,hV,hv⟩ := near hE (show value s E < m+e/2 by unfold m; linarith)
  let A : Finset I := (Finset.univ.erase i).erase j
  let a : A → ℝ := fun z => b z.1
  let d : Unit → ℝ := fun _ => b j
  let T := (V.copies a hr).join (U.copies d hr)
  have cover : E ⊆ T.region := by
    intro x hx
    obtain ⟨k,y,hy,rfl⟩ := hcov x hx
    unfold T
    rw [region_join]
    by_cases hki : k = i
    · right
      subst k
      have hm : y+(b i-b j)/r ∈ U.region := by
        apply hin
        refine mem_thickening_iff.mpr ⟨y,hy,?_⟩
        rw [Real.dist_eq,add_sub_cancel_left,abs_div,abs_of_pos hr]
        exact (div_lt_iff₀ hr).mpr hclose
      have hz := U.copy_mem d hr () hm
      rwa [show d () + r*(y+(b i-b j)/r) = b i+r*y by dsimp [d]; field_simp; ring] at hz
    by_cases hkj : k = j
    · subst k
      exact Or.inr (U.copy_mem d hr () (hU hy))
    exact Or.inl (V.copy_mem a hr ⟨k,by simp [A,hki,hkj]⟩ (hV hy))
  have hn : Fintype.card A + 2 = Fintype.card I := by
    rw [Fintype.card_coe]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
    unfold A
    rw [show 2 = 1 + 1 from rfl,← Nat.add_assoc, Finset.card_erase_add_one hj,
      Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  have hq' : (Fintype.card A:ℝ) * r^s + 2*r^s = 1 := by
    have hn' : (Fintype.card A:ℝ)+2 = (Fintype.card I:ℝ) := by exact_mod_cast hn
    rw [← add_mul, hn', hcard]
  have hT : m ≤ T.cost s := lower s cover
  unfold T at hT
  rw [cost_join,cost_copies,cost_copies,Fintype.card_unit,Nat.cast_one,one_mul] at hT
  have hV' := mul_le_mul_of_nonneg_left hv.le (mul_nonneg (Nat.cast_nonneg (Fintype.card A)) hq.le)
  have hqe := mul_le_mul_of_nonneg_right (show (Fintype.card A:ℝ)*r^s ≤ 1 by linarith) he.le
  have hme := congrArg (fun x : ℝ => x*m) hq'
  dsimp only at hme
  unfold e at *
  linarith

end Tent
end CornerProjection
