import DistinctPressure.StationaryMax

/-!
An averaged supermodular intersection functional vanishes in the absence of
nonzero common finite dimensional invariant subspaces. Pullbacks are injective
and need not be onto.
-/

noncomputable section

open Module

namespace DistinctPressure

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- There is no nonzero finite dimensional subspace invariant under every map. -/
def NoFiniteInvariant (T : ι → V →ₗ[K] V) : Prop :=
  ∀ E : Submodule K V, FiniteDimensional K E → (∀ i, E.map (T i) = E) → E = ⊥

theorem comap_finite_rank {T : V →ₗ[K] V} (ht : Function.Injective T)
    (E : Submodule K V) (hE : FiniteDimensional K E) :
    FiniteDimensional K (E.comap T) ∧ finrank K (E.comap T) ≤ finrank K E := by
  let e := Submodule.equivMapOfInjective T ht (E.comap T)
  have hle := Submodule.map_comap_le T E
  have hf : FiniteDimensional K ((E.comap T).map T) :=
    Submodule.finiteDimensional_of_le hle
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
    e.finrank_eq.trans_le (Submodule.finrank_mono hle)⟩

private theorem image_eq_of_comap_eq {T : V →ₗ[K] V} (ht : Function.Injective T)
    (E : Submodule K V) (hE : FiniteDimensional K E) (he : E.comap T = E) :
    E.map T = E := by
  have hle := Submodule.map_comap_le T E
  rw [he] at hle
  exact Submodule.eq_of_le_of_finrank_le hle
    (Submodule.equivMapOfInjective T ht E).finrank_eq.le

variable [Fintype ι]

/-- A positive stationary supermodular functional would produce a common
finite dimensional invariant subspace by rank-penalized maximization. -/
theorem stationary_supermodular_nonpos
    (T : ι → V →ₗ[K] V) (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (g : Submodule K V → ℝ) (D : ℝ)
    (hzero : g ⊥ = 0)
    (hbound : ∀ E : Submodule K V, FiniteDimensional K E → g E ≤ D)
    (hmod : ∀ E F : Submodule K V, FiniteDimensional K E → FiniteDimensional K F →
      g E + g F ≤ g (E ⊓ F) + g (E ⊔ F))
    (hstat : ∀ E : Submodule K V, FiniteDimensional K E →
      g E = ∑ i, p i * g (E.comap (T i)))
    (W : Submodule K V) (hW : FiniteDimensional K W) : g W ≤ 0 := by
  by_contra! hw
  let t : ℝ := (finrank K W + 1 : ℝ) / g W
  have htpos : 0 < t := by dsimp [t]; positivity
  let f : Submodule K V → ℝ := fun E => t * g E - finrank K E
  have hpos : 0 < f W := by
    dsimp only [f, t]
    rw [div_mul_cancel₀ _ hw.ne']
    linarith
  have hcut (E : Submodule K V) (hE : FiniteDimensional K E) :
      f E ≤ t * D - finrank K E :=
    sub_le_sub (mul_le_mul_of_nonneg_left (hbound E hE) htpos.le) le_rfl
  have hsuper (E F : Submodule K V) (hE : FiniteDimensional K E)
      (hF : FiniteDimensional K F) : f E + f F ≤ f (E ⊓ F) + f (E ⊔ F) := by
    have hd : (finrank K (E ⊔ F : Submodule K V) : ℝ) +
        finrank K (E ⊓ F : Submodule K V) = finrank K E + (finrank K F : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq E F
    dsimp only [f]
    linarith [mul_le_mul_of_nonneg_left (hmod E F hE hF) htpos.le]
  obtain ⟨E, hE, he, hmax, huniq⟩ :=
    supermodular_rank_max f (t * D) hcut hsuper ⟨W, hW, hpos⟩
  have hle (i : ι) : g (E.comap (T i)) ≤ g E := by
    obtain ⟨hfin, hle⟩ := comap_finite_rank (ht i) E hE
    have hd : (finrank K (E.comap (T i)) : ℝ) ≤ finrank K E := by exact_mod_cast hle
    have hu := hmax _ hfin
    dsimp only [f] at hu
    exact le_of_mul_le_mul_left (by linarith) htpos
  have heq (i : ι) : g (E.comap (T i)) = g E := by
    apply (hle i).eq_or_lt.resolve_right
    intro hl
    have hs : ∑ j, p j * g (E.comap (T j)) < ∑ j, p j * g E :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hp j).le)
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hl (hp i)⟩
    rw [← hstat E hE, ← Finset.sum_mul, hp₁, one_mul] at hs
    exact lt_irrefl _ hs
  have hbot : E = ⊥ := by
    apply hf E hE
    intro i
    obtain ⟨hfin, hle⟩ := comap_finite_rank (ht i) E hE
    apply image_eq_of_comap_eq (ht i) E hE
    apply huniq _ hfin hle
    apply (hmax _ hfin).antisymm
    have hd : (finrank K (E.comap (T i)) : ℝ) ≤ finrank K E := by exact_mod_cast hle
    dsimp only [f]
    rw [heq i]
    linarith
  dsimp only [f] at he
  have hge : g E = 0 := (congrArg g hbot).trans hzero
  rw [hge, mul_zero] at he
  exact (not_lt_of_ge (sub_nonpos.mpr (Nat.cast_nonneg _))) he

end DistinctPressure
