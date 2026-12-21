import PhaseDetection.RefinementCycles
import PhaseDetection.RefinementMinimal
import PhaseDetection.RefinementTables
import Mathlib.Data.Fintype.Prod

/-!
# Rank-one refinement of a detectable paired-readout test

This file proves the algebraic assertion in "Rank-one detection at the
same copy number". No estimate for complex moments or comparison of
spectral values enters the proof.

* `minimal_centered_match` minimizes the support of the input columns after
  a translation. All matched tables with those zero entries lie on a line.
* `rank_one_classification` realizes the required equations by changing only
  the second permutation at each readout, and classifies every resulting pair.
* `rank_one_refinement` provides the finite-sum parametrization for the
  companion Gauss-sum argument.

In particular no restriction on the characteristic is needed here.
-/

namespace PhaseDetection.Refinement

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype I] [Fintype J]

/-- A witness anchored at input row i₀. Zero entries of this witness
force the whole anchored solution space to lie on its span. -/
theorem minimal_centered_match (L : J → V →ₗ[K] K) (Q : QuadraticForm K V)
    (π τ : J → Equiv.Perm I) (i₀ : I)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ X Y : I → V, Match L π τ X Y ∧ X i₀ = 0 ∧ defect Q X Y ≠ 0 ∧
      ∀ U W : I → V, Match L π τ U W → U i₀ = 0 →
        (∀ j i, L j (X i) = 0 → L j (U i) = 0) →
        ∃ t : K, U = t • X ∧ W = t • Y := by
  let S := centeredSpace L π τ i₀
  have sep : ∀ z ∈ S, (∀ a, entry L a z = 0) → z = 0 := by
    rintro ⟨X,Y⟩ hxy
    exact entry_separates hinj (mem_centeredSpace.mp hxy).1
  have disj : ∀ u ∈ S, ∀ v ∈ S, (∀ a, entry L a u * entry L a v = 0) →
      defectForm I Q (u - v) = defectForm I Q u + defectForm I Q v := by
    intro u hu v hv
    exact defect_disjoint Q hsep (mem_centeredSpace.mp hu).1 (mem_centeredSpace.mp hv).1
  have det : ∃ z ∈ S, defectForm I Q z ≠ 0 := by
    obtain ⟨X, Y, hm, hq⟩ := hdet
    refine ⟨(translate (-X i₀) X, translate (-X i₀) Y),
      mem_centeredSpace.mpr ⟨hm.translate_rows _, neg_add_cancel _⟩, ?_⟩
    rw [defectForm_apply]
    exact (hm.defect_translate hinj Q (-X i₀)).symm ▸ hq
  obtain ⟨z, hz, hq, line⟩ := minimal_support_line S (entry L) (defectForm I Q) sep disj det
  rw [defectForm_apply] at hq
  obtain ⟨hm, hz₀⟩ := mem_centeredSpace.mp hz
  refine ⟨z.1, z.2, hm, hz₀, hq, ?_⟩
  intro U W hm' hU₀ hsub
  obtain ⟨t, h⟩ := line (U,W) (mem_centeredSpace.mpr ⟨hm', hU₀⟩)
    (fun a => hsub a.1 a.2)
  exact ⟨t, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Paper, step 4. An explicit description of every solution of the refined
test, including all common translations and all scalar multiples. -/
theorem rank_one_classification (L : J → V →ₗ[K] K) (Q : QuadraticForm K V)
    (π τ : J → Equiv.Perm I) (i₀ : I)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (ρ : J → Equiv.Perm I) (X Y : I → V),
      Match L π ρ X Y ∧ X i₀ = 0 ∧ defect Q X Y ≠ 0 ∧
      (∀ U W, Match L π ρ U W → Match L π τ U W) ∧
      ∀ U W, Match L π ρ U W ↔
        ∃ (w : V) (t : K), U = translate w (t • X) ∧ W = translate w (t • Y) := by
  obtain ⟨X, Y, hm, hX, hq, line⟩ :=
    minimal_centered_match L Q π τ i₀ hinj hsep hdet
  obtain ⟨ρ, hρ⟩ := refine_columns hm
  have hr := (hρ X Y).mpr ⟨hm, fun _ _ _ h => h⟩
  refine ⟨ρ, X, Y, hr, hX, hq, fun U W h => ((hρ U W).mp h).1, ?_⟩
  intro U W
  constructor
  · intro h
    obtain ⟨hmatch, he⟩ := (hρ U W).mp h
    have hz : ∀ j i, L j (X i) = 0 → L j (translate (-U i₀) U i) = 0 := by
      intro j i hi
      have huv := he j i i₀ (by rw [hX, map_zero, hi])
      simp only [translate, map_add, map_neg, huv, neg_add_cancel]
    obtain ⟨t, ht, ht'⟩ := line _ _ (hmatch.translate_rows (-U i₀)) (neg_add_cancel _) hz
    refine ⟨U i₀, t, ?_, ?_⟩
    · rw [← ht]
      funext i
      exact (add_neg_cancel_left (U i₀) (U i)).symm
    · rw [← ht']
      funext i
      exact (add_neg_cancel_left (U i₀) (W i)).symm
  · rintro ⟨w, t, rfl, rfl⟩
    exact (hr.scale_rows t).translate_rows w

/-- A row pinned to zero reads off the translation, and nonzero defect
ensures some entry determines the scale parameter. -/
private theorem parameter_injective (Q : QuadraticForm K V) (X Y : I → V)
    (i₀ : I) (hX : X i₀ = 0) (hq : defect Q X Y ≠ 0) :
    Function.Injective (fun wt : V × K =>
      (translate wt.1 (wt.2 • X), translate wt.1 (wt.2 • Y))) := by
  have nonzero : (X,Y) ≠ (0 : Tables I V) := by
    intro he
    have hx : X = 0 := congrArg Prod.fst he
    have hy : Y = 0 := congrArg Prod.snd he
    exact hq (by rw [hx, hy, defect, sub_self])
  rintro ⟨w,t⟩ ⟨w',t'⟩ he
  have h₁ : translate w (t • X) = translate w' (t' • X) := congrArg Prod.fst he
  have h₂ : translate w (t • Y) = translate w' (t' • Y) := congrArg Prod.snd he
  have hw : w = w' := by simpa [translate, hX] using congrFun h₁ i₀
  subst w'
  have ht : t = t' := by
    apply smul_left_injective K nonzero
    apply Prod.ext
    · funext i
      exact add_left_cancel (congrFun h₁ i)
    · funext i
      exact add_left_cancel (congrFun h₂ i)
  rw [ht]

/-- The scalar and translation parameters enter linearly. -/
private def paramMap {L : J → V →ₗ[K] K} {π ρ : J → Equiv.Perm I}
    {X Y : I → V} (hm : Match L π ρ X Y) : (V × K) →ₗ[K] matchingSpace L π ρ where
  toFun wt := ⟨(translate wt.1 (wt.2 • X), translate wt.1 (wt.2 • Y)),
    (hm.scale_rows wt.2).translate_rows wt.1⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    change (translate (a.1 + b.1) ((a.2 + b.2) • X), translate (a.1 + b.1) ((a.2 + b.2) • Y)) =
      (translate a.1 (a.2 • X) + translate b.1 (b.2 • X),
       translate a.1 (a.2 • Y) + translate b.1 (b.2 • Y))
    apply Prod.ext <;> funext i <;> simp [translate, add_smul, add_add_add_comm]
  map_smul' := by
    intro t a
    apply Subtype.ext
    change (translate (t • a.1) ((t * a.2) • X), translate (t • a.1) ((t * a.2) • Y)) =
      (t • translate a.1 (a.2 • X), t • translate a.1 (a.2 • Y))
    apply Prod.ext <;> funext i <;> simp [translate, smul_add, mul_smul]

/-- A linear isomorphism onto the refined space. The first parameter
acts by the common translation, so only the second can contribute to
any difference of two rows. -/
theorem rank_one_linear (L : J → V →ₗ[K] K) (Q : QuadraticForm K V)
    (π τ : J → Equiv.Perm I)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (ρ : J → Equiv.Perm I) (c : K)
      (e : (V × K) ≃ₗ[K] matchingSpace L π ρ),
      c ≠ 0 ∧ (∀ X Y, Match L π ρ X Y → Match L π τ X Y) ∧
      (∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2) ∧
      ∀ w i, (e (w,0)).val.1 i = w ∧ (e (w,0)).val.2 i = w := by
  have ni : Nonempty I := by
    by_contra hi
    letI : IsEmpty I := not_nonempty_iff.mp hi
    obtain ⟨X, Y, _, hq⟩ := hdet
    exact hq (by simp [defect])
  obtain ⟨i₀⟩ := ni
  obtain ⟨ρ, X, Y, hm, hX, hq, old, all⟩ :=
    rank_one_classification L Q π τ i₀ hinj hsep hdet
  let f := paramMap hm
  have fi : Function.Injective f := by
    intro a b he
    exact parameter_injective Q X Y i₀ hX hq (congrArg Subtype.val he)
  have fs : Function.Surjective f := by
    rintro ⟨⟨U,W⟩, h⟩
    obtain ⟨w, t, hu, hw⟩ := (all U W).mp h
    exact ⟨(w,t), Subtype.ext (Prod.ext hu.symm hw.symm)⟩
  refine ⟨ρ, defect Q X Y, LinearEquiv.ofBijective f ⟨fi, fs⟩, hq, old, ?_, ?_⟩
  · rintro ⟨w,t⟩
    exact ((hm.scale_rows t).defect_translate hinj Q w).trans (defect_scale Q X Y t)
  · intro w i
    change translate w ((0 : K) • X) i = w ∧ translate w ((0 : K) • Y) i = w
    simp [translate]

/-- Exact rank-one parametrization. The first permutation stays unchanged,
the refined test preserves all old constraints, and the defect becomes
a nonzero multiple of the square of the second coordinate. -/
theorem rank_one_refinement (L : J → V →ₗ[K] K) (Q : QuadraticForm K V)
    (π τ : J → Equiv.Perm I)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (ρ : J → Equiv.Perm I) (c : K)
      (e : (V × K) ≃ {z : (I → V) × (I → V) // Match L π ρ z.1 z.2}),
      c ≠ 0 ∧ (∀ X Y, Match L π ρ X Y → Match L π τ X Y) ∧
      ∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2 := by
  obtain ⟨ρ, c, e, hc, old, hq, _⟩ := rank_one_linear L Q π τ hinj hsep hdet
  exact ⟨ρ, c, e.toEquiv, hc, old, hq⟩

end PhaseDetection.Refinement
