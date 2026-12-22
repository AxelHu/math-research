import EntropySubgroups.Spectrum.Lift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod

/-!
# Compressing the family of characters

Each real lift is recorded only on X and D. On the span of these records,
restriction to X is injective. A vector in its kernel would have to double
its largest absolute value on D while remaining on D.
-/

noncomputable section

open Finset Submodule
open scoped Pointwise

namespace EntropySubgroups.Spectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]

private def record (X D : Finset G) (Γ : Finset (AddChar G ℂ)) (i : ↥Γ) :
    (↥X → ℝ) × (↥D → ℝ) :=
  (fun x => turn i.val x.val, fun d => turn i.val d.val)

variable [DecidableEq G] {X D : Finset G} {Γ : Finset (AddChar G ℂ)}

private theorem span_relation (hx : X ⊆ D+D)
    (hs : ∀ ψ ∈ Γ, ∀ u ∈ D, |turn ψ u| ≤ 1/8)
    (d e : ↥D) (x : ↥X) (h : d.val + d.val = x.val + e.val)
    {f} (hf : f ∈ span ℝ (Set.range (record X D Γ))) :
    f.2 d + f.2 d = f.1 x + f.2 e := by
  induction hf using Submodule.span_induction with
  | mem f hmem =>
    obtain ⟨i, rfl⟩ := hmem
    exact turn_double i.val (hs i.val i.property) d.property e.property (hx x.property) h
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    linarith only [hf, hg]
  | smul r f _ hf =>
    change r * f.2 d + r * f.2 d = r * f.1 x + r * f.2 e
    rw [← mul_add, ← mul_add, hf]

private theorem records_disjoint (hx : X ⊆ D+D) (hc : D+D ⊆ X+D)
    (hs : ∀ ψ ∈ Γ, ∀ u ∈ D, |turn ψ u| ≤ 1/8) :
    Disjoint (span ℝ (Set.range (record X D Γ)))
      (LinearMap.ker (LinearMap.fst ℝ (↥X → ℝ) (↥D → ℝ))) := by
  refine Submodule.disjoint_def.mpr fun f hf hker => ?_
  have hfirst : f.1 = 0 := LinearMap.mem_ker.mp hker
  refine Prod.ext hfirst (funext fun w => ?_)
  obtain ⟨d, _, hmax⟩ := exists_max_image univ (fun i : ↥D => |f.2 i|) ⟨w, mem_univ w⟩
  obtain ⟨x, hX, e, hE, he⟩ := mem_add.mp (hc (add_mem_add d.property d.property))
  let e' : ↥D := ⟨e, hE⟩
  have hh := span_relation hx hs d e' ⟨x, hX⟩ he.symm hf
  rw [hfirst, Pi.zero_apply, zero_add, ← two_mul] at hh
  have hdouble : 2 * |f.2 d| = |f.2 e'| := by
    rw [← hh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change f.2 w = 0
  apply abs_eq_zero.mp
  exact le_antisymm (by linarith only [hdouble, hmax e' (mem_univ _), hmax w (mem_univ _)])
    (abs_nonneg _)

/-- A subfamily of at most |X| characters detects precisely the common
zero set of the original family on D. -/
theorem separating_indices (hx : X ⊆ D+D) (hc : D+D ⊆ X+D)
    (hs : ∀ ψ ∈ Γ, ∀ u ∈ D, |turn ψ u| ≤ 1/8) :
    ∃ (r : ℕ) (ι : Fin r → ↥Γ), r ≤ X.card ∧
      ∀ d ∈ D, (∀ i, circleChar (ι i).val d = 0) →
        ∀ ψ ∈ Γ, circleChar ψ d = 0 := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ (record X D Γ)
  letI := Fintype.ofInjective a ha
  have hli' := hli.map (hspan.symm ▸ records_disjoint hx hc hs)
  have hcard := hli'.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe] at hcard
  refine ⟨Fintype.card κ, a ∘ (Fintype.equivFin κ).symm, hcard, ?_⟩
  intro d hd hzero ψ hψ
  let u : ↥D := ⟨d, hd⟩
  have hvanish (f) (hf : f ∈ span ℝ (Set.range (record X D Γ ∘ a))) : f.2 u = 0 := by
    induction hf using Submodule.span_induction with
    | mem f hmem =>
      obtain ⟨i, rfl⟩ := hmem
      have hi : circleChar (a i).val d = 0 := by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hzero (Fintype.equivFin κ i)
      change turn (a i).val d = 0
      apply abs_eq_zero.mp
      rw [← norm_circleChar, hi, norm_zero]
    | zero => rfl
    | add f g _ _ hf hg =>
      change f.2 u + g.2 u = 0
      rw [hf, hg, zero_add]
    | smul r f _ hf =>
      change r * f.2 u = 0
      rw [hf, mul_zero]
  have hp : turn ψ d = 0 := hvanish (record X D Γ ⟨ψ, hψ⟩)
    (by rw [hspan]; exact subset_span (Set.mem_range_self _))
  exact norm_eq_zero.mp (by rw [norm_circleChar, hp, abs_zero])

end EntropySubgroups.Spectrum
