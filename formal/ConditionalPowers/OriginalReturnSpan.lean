import ConditionalPowers.OriginalReturnInvariant

/-! Finite spanning auxiliary returns. Full affine span for each arm
propagates first to the original product, then to the fixed points of
actual neutral returns, and finally to a finite alphabet of such words. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords ResonantClocks.Resonance OriginalCanonicalCodes
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

theorem product_span : affineSpan ℝ (carrier S) = ⊤ := by
  let K := affineSpan ℝ (carrier S)
  have free (s : Finset S.J) : ∀ x : Space S, (∀ i ∉ s, x i ∈ range (S.E i)) → x ∈ K := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      exact subset_affineSpan ℝ _ ((mem_iff S x).mpr fun i => hx i (by simp))
    | @insert i s _ ih =>
      intro x hx
      let c := x - Pi.single i (x i)
      let f : S.T i →ᵃ[ℝ] Space S :=
        AffineMap.const ℝ _ c + (LinearMap.single ℝ S.T i).toAffineMap
      have hall : affineSpan ℝ (range (S.E i)) ≤ K.comap f := by
        rw [affineSpan_le]
        intro z hz
        apply AffineSubspace.mem_comap.mpr
        apply ih
        intro j hj
        change (x j - Pi.single i (x i) j) + Pi.single i z j ∈ range (S.E j)
        by_cases e : j = i
        · subst j
          simpa using hz
        · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,sub_zero,add_zero]
          exact hx j (by simp [e,hj])
      rw [S.span] at hall
      have he : f (x i) = x := sub_add_cancel x _
      rw [←he]
      exact AffineSubspace.mem_comap.mp (hall (AffineSubspace.mem_top ℝ _ _))
  apply top_unique
  intro x _
  exact free Finset.univ x (by simp)

variable [Nonempty S.J] {Q : Type*} [Group Q] [Finite Q]

def neutral (χ : Label S.d Q) : Set (Block S) := {w | χ.read w.letters = 1}

theorem fixed_dense (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    closure (fixed '' neutral S χ) = carrier S := by
  apply le_antisymm
  · exact closure_minimal (image_subset_iff.mpr fun w _ => fixed_mem w) (compact S).isClosed
  · intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨w,hw,h⟩ := arbitrarily_small S hc χ hx hε
    refine ⟨fixed w,⟨w,hw,rfl⟩,?_⟩
    simpa [fixed_eq,dist_comm] using h _ (fixed_mem w)

theorem fixed_span (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    affineSpan ℝ (fixed '' neutral S χ) = ⊤ := by
  apply top_unique
  rw [←product_span S,affineSpan_le,←fixed_dense S hc χ]
  exact closure_minimal (subset_affineSpan _ _)
    (AffineSubspace.closed_of_finiteDimensional _)

theorem auxiliary (hc : ∀ i j, Comm S.d i j) (χ : Label S.d Q) :
    ∃ D : Set (Block S), D.Finite ∧ D ⊆ neutral S χ ∧
      affineSpan ℝ (fixed '' D) = ⊤ := by
  obtain ⟨s,hs,b,hb⟩ := AffineBasis.exists_affine_subbasis (fixed_span S hc χ)
  letI : Finite s := b.finite
  choose w hw he using fun i : s => hs i.property
  refine ⟨range w, finite_range _,range_subset_iff.mpr hw,?_⟩
  apply top_unique
  rw [←b.tot,affineSpan_le]
  rintro _ ⟨i,rfl⟩
  rw [hb]
  exact subset_affineSpan ℝ _ ⟨w i,mem_range_self _,he i⟩

end ConditionalPowers.OriginalReturnClass
