import ConditionalPowers.OriginalReturnFamilies
import ConditionalPowers.OriginalBareApplications

/-! The image of the original attractor has a countable compact
exhaustion obtained from *local* upper box bounds. A common placement
works for all choices of weighted alphabets. -/

noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalReturnClass OriginalReturnCarrier OriginalBareApplications

theorem sequence {A : Type*} {good : A → Prop} {price : A → ℝ} {t : ℝ}
    (supremum : IsLUB (price '' {b | good b}) t) :
    ∃ B : ℕ → A, (∀ n, good (B n)) ∧ Monotone (price ∘ B) ∧
      Tendsto (price ∘ B) atTop (𝓝 t) := by
  obtain ⟨x,hx,_⟩ := supremum.exists_between (sub_lt_self t zero_lt_one)
  have ne : (price '' {b | good b}).Nonempty := ⟨x,hx⟩
  obtain ⟨d,dm,dl,dr⟩ := exists_seq_tendsto_sSup ne ⟨t,supremum.1⟩
  rw [supremum.csSup_eq ne] at dl
  choose B hb he using dr
  rw [←show price ∘ B = d from funext he] at dl dm
  exact ⟨B,hb,dm,dl⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

theorem compact_X : IsCompact S.X :=
  (isCompact_pi_infinite (fun i => compact (S.arm i))).image S.e.continuous

theorem pieces [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y]
    {O : Set F} (ou : IsOpen O) {G : F → Y} (cont : ContinuousOn G O)
    {t : ℝ≥0} (localBox : ∀ K : Set F, IsCompact K → K ⊆ O →
      BoxProducts.coversAtMost (G '' (S.X ∩ K)) t) :
    ∃ P : ℕ → Set Y, G '' (S.X ∩ O) = ⋃ n, P n ∧
      (∀ n, IsCompact (P n)) ∧ ∀ n, BoxProducts.coversAtMost (P n) t := by
  letI : LocallyCompactSpace O := ou.locallyCompactSpace
  have sig : IsSigmaCompact O := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,h⟩ := sig
  have sub (n : ℕ) : K n ⊆ O := h ▸ subset_iUnion K n
  refine ⟨fun n => G '' (S.X ∩ K n),?_,?_,fun n => localBox _ (hK n) (sub n)⟩
  · rw [←h,inter_iUnion,image_iUnion]
  · intro n
    exact (S.compact_X.inter (hK n)).image_of_continuousOn
      (cont.mono fun _ hx => sub n hx.2)

variable {S} {χ : S.Labels}

namespace Family
variable (B : S.Family χ) (w : S.Tuple)

def realized : Return F :=
  ⟨B.bare,(S.action w).move,(S.action w).forward,(S.action w).backward⟩

theorem in_original {O : Set F} (hw : S.Fits χ O w) :
    ∀ z, placed (B.realized w).member z ∈ S.X ∩ O := by
  intro z
  exact ⟨S.action_stable w (B.raw_inside z),hw.2 (B.raw_inside z)⟩

theorem image_inside {O : Set F} (hw : S.Fits χ O w) {Y : Type} (G : F → Y) :
    range (G ∘ placed (B.realized w).member) ⊆ G '' (S.X ∩ O) := by
  rintro _ ⟨z,rfl⟩
  exact ⟨_,B.in_original w hw z,rfl⟩

end Family
end ConditionalPowers.OriginalReturnProducts.Sources
