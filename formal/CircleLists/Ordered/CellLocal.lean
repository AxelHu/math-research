import CircleLists.Ordered.SpatialSmall

/-! One-cell support forces all other cells of a measurable partition to be annihilated. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open scoped InnerProductSpace

variable {Z J : Type*} [MeasurableSpace Z] (ρ : Measure Z)
variable (t : Finset J) (A : J → Set Z) (h : ∀ j, MeasurableSet (A j))

theorem cut_exclusive {i j : J} (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j)
    (hone : ∀ᵐ z ∂ρ, load t A z = 1) :
    cut ρ (h i) * cut ρ (h j) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply]
  apply Lp.ext
  filter_upwards [hone,cut_rep ρ (h i) (cut ρ (h j) x),
    cut_rep ρ (h j) x,Lp.coeFn_zero ℂ 2 ρ] with z hz hv hu he
  rw [he,hv]
  by_cases hz' : z ∈ A i
  · have hy : z ∉ A j := by
      intro hy
      let w (k : J) := (A k).indicator (fun _ => (1 : ℝ)) z
      have ht : ({i,j} : Finset J) ⊆ t := insert_subset hi (singleton_subset_iff.mpr hj)
      have hn (k : J) : 0 ≤ w k := by
        by_cases hk : z ∈ A k <;> simp [w,hk]
      have hall := sum_le_sum_of_subset_of_nonneg (f:=w) ht (fun k _ _ => hn k)
      change (∑ k ∈ ({i,j} : Finset J), w k) ≤ load t A z at hall
      rw [hz,sum_insert (by simp [hne]),sum_singleton] at hall
      norm_num [w,hz',hy] at hall
    simp [hz',hu,hy]
  · simp [hz']

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem on_or_off (T : Lp ℂ 2 ρ →L[ℂ] X)
    (hone : ∀ᵐ z ∂ρ, load t A z = 1)
    (ht : ∃ i ∈ t, T.comp (cut ρ (h i)) = T) {j : J} (hj : j ∈ t) :
    T.comp (cut ρ (h j)) = T ∨ T.comp (cut ρ (h j)) = 0 := by
  obtain ⟨i,hi,hit⟩ := ht
  by_cases hne : i = j
  · subst j
    exact Or.inl hit
  right
  apply ContinuousLinearMap.ext
  intro x
  have hz := DFunLike.congr_fun hit (cut ρ (h j) x)
  change T (cut ρ (h i) (cut ρ (h j) x)) = T (cut ρ (h j) x) at hz
  rw [←ContinuousLinearMap.mul_apply,cut_exclusive ρ t A h hi hj hne hone,
    ContinuousLinearMap.zero_apply,map_zero] at hz
  exact hz.symm

end Average

end CircleLists.Ordered
