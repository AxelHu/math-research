import DependentRotations.WeakLiftFinite

/-!
# Compactness over arbitrary rooted trees and all monotone height parameters
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open scoped commutatorElement

variable {I K : Type*} [PartialOrder I] [OrderBot I] [Group K]
  {H : Subgroup K} {d : K → K → ℝ} {a b : H} {s C η : ℝ} {x : I → H} {τ : I → ℝ}
  [TopologicalSpace K] [IsTopologicalGroup K]

omit [IsTopologicalGroup K] in
theorem freeDist_continuous (hc : Continuous fun z : K × K => d z.1 z.2) :
    Continuous fun z : (H × H) × (H × H) => freeDist d z.1 z.2 := by
  unfold freeDist
  exact (hc.comp (show Continuous (fun z : (H × H) × (H × H) =>
    (z.1.1.val, z.2.1.val)) by fun_prop)).add
    (hc.comp (show Continuous (fun z : (H × H) × (H × H) =>
      (z.1.2.val, z.2.2.val)) by fun_prop))

variable [T2Space K] [CompactSpace H]

/-- The height bound survives an arbitrary intersection of finite meshes. -/
theorem tree_lift (hd : BracketDistance d) (hc : Continuous fun z : K × K => d z.1 z.2)
    (hC : 0 ≤ C / s) (ho : LiftsAt d a b s C η) (hx : SmallTree d s C η x τ) :
    ∃ F : I → H × H, F ⊥ = 1 ∧ (∀ i, imagePair a b (F i) = x i) ∧
      ∀ i j, i ≤ j → freeDist d (F j) (F i) ≤ (C / s) * (τ j - τ i) := by
  classical
  let E (p : I × I) := {F : I → H × H | F ⊥ = 1 ∧ imagePair a b (F p.1) = x p.1 ∧
    (p.1 ≤ p.2 → freeDist d (F p.2) (F p.1) ≤ (C / s) * (τ p.2 - τ p.1))}
  have closed (p : I × I) : IsClosed (E p) := by
    have him : Continuous (imagePair a b) := by
      change Continuous (fun p : H × H => imagePair a b p)
      simp only [imagePair, moves, commutatorElement_def]
      fun_prop
    have hfree := (freeDist_continuous (H := H) hc).comp
      (show Continuous (fun F : I → H × H => (F p.2, F p.1)) by fun_prop)
    unfold E
    rw [Set.setOf_and, Set.setOf_and]
    refine (isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_eq (him.comp (continuous_apply _)) continuous_const).inter ?_)
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, true_implies]
      exact isClosed_le hfree continuous_const
    · simp [hp]
  have finite (T : Finset (I × I)) : (⋂ p ∈ T, E p).Nonempty := by
    let S := insert ⊥ (T.image Prod.fst ∪ T.image Prod.snd)
    obtain ⟨F, hF⟩ := finite_lift hd hC ho hx S (Finset.mem_insert_self ..)
    refine ⟨F, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp => ?_⟩
    have hi : p.1 ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    have hj : p.2 ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    exact ⟨hF.root, hF.image _ hi, hF.step _ hi _ hj⟩
  obtain ⟨F, hF⟩ := CompactSpace.iInter_nonempty closed finite
  have he (i j : I) : F ∈ E (i, j) := Set.mem_iInter.mp hF _
  exact ⟨F, (he ⊥ ⊥).1, fun i => (he i i).2.1, fun i j => (he i j).2.2⟩

end DependentRotations.Mixing.Two
