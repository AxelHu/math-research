module
public import CommutingLifts.DetTable

/-!
# Integral interpolation of plane alternants, in all sizes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial
open Equiv (Perm)

variable {n : ℕ}

private theorem fused_comp (t : ListExp n → YExp n) (p : Exp₂ → ℕ)
    (ht : ∀ z k, t z k = p (z k)) (f : ListExp n) (π : Permutation n) (i j : Fin n) :
    Finsupp.mapDomain (fuse i j) (t (f ∘ (π * Equiv.swap i j : Permutation n))) =
    Finsupp.mapDomain (fuse i j) (t (f ∘ π)) := by
  have he : t (f ∘ (π * Equiv.swap i j : Permutation n)) =
      Finsupp.mapDomain (Equiv.swap i j) (t (f ∘ π)) := by
    ext k
    obtain ⟨u,rfl⟩ := (Equiv.swap i j).surjective k
    rw [Finsupp.mapDomain_apply_of_injective (Equiv.swap i j).injective]
    simp [ht]
  rw [he, ← Finsupp.mapDomain_comp, show fuse i j ∘ Equiv.swap i j = fuse i j
    from funext (fuse_swap i j)]

theorem detTable_collapse (d : ℕ) (f : ListExp n) (x : Powers n) (w : Word n n)
    {i j : Fin n} (hij : i ≠ j) : collapse d (detTable f) x w i j = 0 := by
  by_cases hw : w = (1 : Permutation n).toEmbedding
  · simp only [collapse, detTable, ite_eq_left hw, map_sum]
    rw [sum_comm]
    refine sum_involution (fun π _ => π * Equiv.swap i j) ?_ ?_ (fun _ _ => mem_univ _) ?_
    · intro π _
      have hx := fused_comp horiz Prod.fst horiz_apply f π i j
      have hy := fused_comp vert Prod.snd vert_apply f π i j
      simp only [block, apply_ite (rename _), rename_monomial, map_zero, sum_ite_eq',
        merge_membership (d := d) hij x hx, hy, map_mul, Perm.sign_swap hij]
      split <;> simp
    · intro π _ _ he
      have hh := Equiv.congr_fun he i
      exact hij (π.injective (by simpa using hh.symm))
    · intro π _
      ext k
      simp
  · simp only [collapse, detTable, ite_eq_right hw, map_zero, sum_const_zero]

theorem detTable_compatible (d : ℕ) (f : ListExp n) : Compatible d (detTable f) := by
  intro x w i j hij
  rw [detTable_collapse d f x w hij, detTable_collapse d f x _ hij]

theorem detTable_realized (f : ListExp n) : Realized (detTable f) := by
  cases n with
  | zero =>
    let F (π : Permutation 0) : Table 0 0 ℤ :=
      atom (horiz (f ∘ π)) (vert (f ∘ π)) 0 0 (Perm.sign π : ℤ)
    have he : detTable f = ∑ π, F π := by
      funext x w
      have hw : w = (1 : Permutation 0).toEmbedding := Subsingleton.elim _ _
      simp only [detTable, ite_eq_left hw, Finset.sum_apply, F, atom, exponents, block,
        Finsupp.mapDomain_zero, add_zero]
    rw [he]
    exact Realized.sum _ _ fun _ _ => .term ..
  | succ n =>
    exact interpolate_table (detTable_graded f) (detTable_compatible _ f)

/-- Integer interpolation of every alternant on the plane, uniformly in size. -/
theorem integral_interpolation (n : ℕ) (f : ListExp n) : Interpolates f := by
  obtain ⟨k, a, b, c, h⟩ := (detTable_realized f).expansion
  refine ⟨k, a, b, c, ?_⟩
  intro σ
  exact Finsupp.ext fun z => (h σ z).trans (detTable_read f σ z)

end Plane

end
end CommutingLifts
