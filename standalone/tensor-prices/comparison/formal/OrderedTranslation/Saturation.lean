module

public import OrderedTranslation.Ray

@[expose] public section

/-!
# Saturation of the layer image

Suppose the residue depends on n evaluations. At layer d greater
than (n-1)(p-1), scalar homogeneity already forces all the necessary
differences to vanish. Construct a universal word separately for each
ray of evaluation patterns. This allows arbitrary input groups, and
the evaluation coordinates need not be independent.
-/

namespace OrderedPhases.Translation

open scoped Classical

variable {X : Type*} [AddGroup X] {p r : ℕ} [Fact p.Prime]
  {F : Functions X p} {S : Finset X}

theorem saturation (hd : Deep r F)
    (hn : ∀ ℓ, ∃ g ∈ ⁅N (ZMod p),N (ZMod p)⁆,
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) g)
    (hh : Homogeneous r F)
    (hs : ∀ ℓ k : Dual X p, (∀ z ∈ S, ℓ z = k z) →
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) (F k))
    (hl : (S.card - 1) * (p-1) < r+1) :
    ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) (C ℓ) := by
  have single (A : Set (S → ZMod p)) :
      ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
        trunc _ (r+1) (C ℓ) = if ray S ℓ = A then trunc _ (r+1) (F ℓ) else 1 := by
    by_cases h : ∃ a : Dual X p, ray S a = A ∧ ∃ x ∈ S, a x ≠ 0
    · obtain ⟨a,rfl,x,hx,hax⟩ := h
      obtain ⟨g,hg,he⟩ := hn a
      exact ray_word hd hh hs hl a x hx hax hg he
    refine ⟨1,Subgroup.one_mem _,fun ℓ => ?_⟩
    rw [Pi.one_apply,map_one]
    split
    · rename_i hr
      have hz : ∀ z ∈ S, ℓ z = scale 0 ℓ z := by
        intro z hz
        have hz' : ℓ z = 0 := by
          by_contra hnz
          exact h ⟨ℓ,hr,z,hz,hnz⟩
        simp [scale,hz']
      rw [hs ℓ _ hz,hh]
      simp
      exact (trunc (Ambient (ZMod p)) (r+1)).map_one.symm
    rfl
  have combine (T : Finset (Set (S → ZMod p))) :
      ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
        trunc _ (r+1) (C ℓ) = if ray S ℓ ∈ T then trunc _ (r+1) (F ℓ) else 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,Subgroup.one_mem _,by simp; exact (trunc (Ambient (ZMod p)) (r+1)).map_one⟩
    | @insert A T ha ih =>
      obtain ⟨C,hC,hc⟩ := ih
      obtain ⟨D,hD,hD'⟩ := single A
      refine ⟨D*C,Subgroup.mul_mem _ hD hC,fun ℓ => ?_⟩
      rw [Pi.mul_apply,map_mul,hD',hc]
      by_cases he : ray S ℓ = A
      · simp [he,ha]
        exact mul_one _
      simp [he]
      exact one_mul _
  obtain ⟨C,hC,hc⟩ := combine Finset.univ
  exact ⟨C,hC,fun ℓ => by simpa using (hc ℓ).symm⟩

end OrderedPhases.Translation
