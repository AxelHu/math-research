import ProfileRigidity.Cancellation
import ProfileRigidity.SourceCut
import Mathlib.Algebra.Algebra.Defs

/-!
# The positive source obstruction

This is the last deterministic contradiction in Section 7 of paper 317.
The module `K` models compact pure point measures. The domain `T` models
compact distributions. Only the former requires separation by atom values.
No assertion of positivity is made about signed table entries or generators.
-/

namespace ProfileRigidity

variable {ι R E K T G : Type*} [Fintype ι] [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup K] [Module R K] [CommRing T] [Algebra R T] [AddCommGroup G]

/-- Data before cutting. Each source provides a weighted translated positive
profile `β u` and a full table row `A u`. Only the uncut atom equations enter.
The two gaps and the source data may be chosen after `d` and `a` are fixed. -/
structure PositiveOrbit (I : Finset ι) (d : R) (a : ι → ι → R) (α : ι → E)
    (Q : E →ₗ[R] K →ₗ[R] T) (ev : K →+ (ℝ → G)) (mass : T →+ ℝ) (D : T) where
  Ω : Type
  pos : Ω → ℝ
  L₀ : ℝ
  L₁ : ℝ
  gaps : SourceGaps pos (L₀ + L₁)
  A : Ω → ι → K
  β : Ω → T
  table : ∀ u j y, ev (A u j) y ≠ 0 → |y - pos u| ≤ L₀
  denSpread : Propagates ev d L₁
  coeffSpread : ∀ j, ∀ i ∈ I, Propagates ev (a j i) L₁
  balance : ∀ j t, ∑ᶠ u, ev (d • A u j - ∑ i ∈ I, a j i • A u i) t = 0
  generator : ∀ u, (∑ j, Q (α j) (A u j)) = D * β u
  nonnegative : ∀ u, 0 ≤ mass (β u)
  atZero : ∃ u, pos u = 0 ∧ 0 < mass (β u)

namespace PositiveOrbit

variable {I : Finset ι} {d : R} {a : ι → ι → R} {α : ι → E}
  {Q : E →ₗ[R] K →ₗ[R] T} {ev : K →+ (ℝ → G)} {mass : T →+ ℝ} {D : T}

/-- Each retained column includes all atoms from each retained source. -/
noncomputable def cut (O : PositiveOrbit I d a α Q ev mass D) (j : ι) : K :=
  ∑ u ∈ O.gaps.retained, O.A u j

/-- The original equations survive the source cut, with no bound on the
radii of the `α` or the profiles `β`. -/
theorem cut_expand (O : PositiveOrbit I d a α Q ev mass D) (hev : Function.Injective ev)
    (j : ι) : d • O.cut j = ∑ i ∈ I, a j i • O.cut i :=
  O.gaps.cut_expansion ev hev I d a O.A O.table O.denSpread O.coeffSpread O.balance j

/-- The finite sum of retained positive profiles has positive mass because
a source centred at zero survives. -/
theorem cut_mass_pos (O : PositiveOrbit I d a α Q ev mass D) :
    0 < mass (∑ u ∈ O.gaps.retained, O.β u) := by
  obtain ⟨u, hu, hpos⟩ := O.atZero
  rw [map_sum]
  exact Finset.sum_pos' (fun v _ => O.nonnegative v) ⟨u, O.gaps.retain_zero hu, hpos⟩

/-- The sourcewise generator identity is summed only after the finite cut. -/
theorem cut_generator (O : PositiveOrbit I d a α Q ev mass D) :
    (∑ j, Q (α j) (O.cut j)) = D * ∑ u ∈ O.gaps.retained, O.β u := by
  simp only [cut, map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => O.generator u)

/-- Even an empty selected family is impossible. We use nonvanishing of
the two factors in the domain, without assuming that their masses are nonzero. -/
theorem obstruction [IsDomain T] (O : PositiveOrbit I d a α Q ev mass D)
    (hev : Function.Injective ev) (hemb : Function.Injective (algebraMap R T))
    (hd : d ≠ 0) (hD : D ≠ 0) (hcancel : ∀ i ∈ I, ∑ j, a j i • α j = 0) : False := by
  have hzero : d • (∑ j, Q (α j) (O.cut j)) = 0 := by
    rw [← regroup I d a (O.cut_expand hev) Q α]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hcancel i hi, map_zero, LinearMap.zero_apply]
  have hsum : (∑ u ∈ O.gaps.retained, O.β u) ≠ 0 := by
    intro hz
    have h := O.cut_mass_pos
    rw [hz, map_zero] at h
    exact lt_irrefl _ h
  have hd' : algebraMap R T d ≠ 0 := fun h => hd ((map_eq_zero_iff _ hemb).mp h)
  rw [O.cut_generator, Algebra.smul_def] at hzero
  exact mul_ne_zero hd' (mul_ne_zero hD hsum) hzero

end PositiveOrbit

variable {S M N : Type*} [IsDomain R] [CommRing S] [IsDomain S] [IsDomain T]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Combined endpoint. Given the analytic segment witnesses and the uncut
orbit data, the original pairing cannot land in the allowed right-hand
submodule. The orbit need only be available for each fixed reduction
separately. No common realization for all reductions is stipulated. -/
theorem noPositiveOrbitRelation (x : ι → M) (P : E →ₗ[R] M →ₗ[R] N)
    (C : Submodule R N) (α : ι → E)
    (hseg : ∀ I : Finset ι, I.Nonempty → ∀ V : ι → E, (∃ i ∈ I, V i ≠ 0) →
      (∑ i ∈ I, P (V i) (x i)) ∈ C → SegmentWitness R S x I)
    (Q : E →ₗ[R] K →ₗ[R] T) (ev : K →+ (ℝ → G)) (mass : T →+ ℝ) (D : T)
    (hev : Function.Injective ev) (hemb : Function.Injective (algebraMap R T))
    (hD : D ≠ 0)
    (horbit : ∀ B : ColumnReduction R x,
      Nonempty (PositiveOrbit B.basis B.den B.coeff α Q ev mass D)) :
    (∑ j, P (α j) (x j)) ∉ C := by
  intro hα
  obtain ⟨B, hcancel⟩ := existsReductionWithCancellation x P C hseg
  obtain ⟨O⟩ := horbit B
  exact O.obstruction hev hemb B.den_ne_zero hD (hcancel α hα)

end ProfileRigidity
