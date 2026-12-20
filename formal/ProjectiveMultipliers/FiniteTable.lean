import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Positive evaluations detect all group evaluations in a finite-dimensional
space of translates. The detecting list is chosen once, before the test. -/

noncomputable section

namespace ProjectiveMultipliers

variable {𝕜 G : Type*} [Field 𝕜] [Group G]

/-- Functions whose left translates stay in the ambient test space,
and which vanish on the positive semigroup. -/
private def vanishing (S : Subsemigroup G) (V : Submodule 𝕜 (G → 𝕜)) :
    Submodule 𝕜 (G → 𝕜) where
  carrier := {f | (∀ g : G, (fun x => f (g*x)) ∈ V) ∧ ∀ x ∈ S, f x = 0}
  zero_mem' := ⟨fun _ => V.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun a => V.add_mem (hf.1 a) (hg.1 a), fun x hx => by
      rw [Pi.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩
  smul_mem' := by
    intro t f hf
    exact ⟨fun a => V.smul_mem t (hf.1 a), fun x hx => by
      rw [Pi.smul_apply, hf.2 x hx, smul_zero]⟩

private def translate (g : G) : (G → 𝕜) →ₗ[𝕜] (G → 𝕜) where
  toFun f := fun x => f (g*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inverse_stable (W : Submodule 𝕜 (G → 𝕜))
    [FiniteDimensional 𝕜 W] {g : G}
    (hg : ∀ f ∈ W, translate g f ∈ W) :
    ∀ f ∈ W, translate g⁻¹ f ∈ W := by
  let L : W →ₗ[𝕜] W := (translate g).restrict hg
  have hi : Function.Injective L := by
    intro f f' he
    apply Subtype.ext
    funext x
    have h : f.val (g*(g⁻¹*x)) = f'.val (g*(g⁻¹*x)) :=
      congrArg (fun z : W => z.val (g⁻¹*x)) he
    simpa only [mul_inv_cancel_left] using h
  intro f hf
  obtain ⟨v, hv⟩ := (LinearMap.surjective_of_injective hi) ⟨f, hf⟩
  have he : translate g⁻¹ f = v.val := by
    funext x
    have h : v.val (g*(g⁻¹*x)) = f (g⁻¹*x) :=
      congrArg (fun z : W => z.val (g⁻¹*x)) hv
    rw [mul_inv_cancel_left] at h
    exact h.symm
  rw [he]
  exact v.property

/-- The identity need not be a positive word. -/
theorem group_vanishing (S : Subsemigroup G) (hs : (S : Set G).Nonempty)
    (V : Submodule 𝕜 (G → 𝕜)) [FiniteDimensional 𝕜 V]
    (f : G → 𝕜) (hf : ∀ g, (fun x => f (g*x)) ∈ V)
    (hz : ∀ x ∈ S, f x = 0) :
    ∀ x ∈ Subgroup.closure (S : Set G), f x = 0 := by
  let W := vanishing S V
  have hWV : W ≤ V := by
    intro v hv
    simpa only [one_mul] using hv.1 1
  letI : FiniteDimensional 𝕜 W := Submodule.finiteDimensional_of_le hWV
  have move (g : G) (hg : g ∈ Subgroup.closure (S : Set G)) :
      ∀ v ∈ W, translate g v ∈ W := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro v hv
      constructor
      · intro a
        change (fun x => v (g*(a*x))) ∈ V
        simp only [← mul_assoc]
        exact hv.1 (g*a)
      · intro x hx
        exact hv.2 (g*x) (S.mul_mem hg hx)
    | one =>
      intro v hv
      change (fun x : G => v (1*x)) ∈ W
      simpa only [one_mul] using hv
    | mul x y _ _ hx hy =>
      intro v hv
      change (fun t => v (x*y*t)) ∈ W
      simp only [mul_assoc]
      exact hy _ (hx v hv)
    | inv _ _ ih => exact inverse_stable W ih
  intro x hx
  obtain ⟨a, ha⟩ := hs
  have h := move (x*a⁻¹) (Subgroup.mul_mem _ hx
      (Subgroup.inv_mem _ (Subgroup.subset_closure ha))) f ⟨hf,hz⟩
  have hev : f (x*a⁻¹*a) = 0 := h.2 a ha
  simpa only [inv_mul_cancel_right] using hev

omit [Group G] in
/-- Evaluation on an arbitrary set is detected by a subset of
cardinality at most the dimension of the function space. -/
theorem sample_table (S : Set G)
    (V : Submodule 𝕜 (G → 𝕜)) [FiniteDimensional 𝕜 V] :
    ∃ T : Set G, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ Module.finrank 𝕜 V ∧
      ∀ f ∈ V, (∃ g ∈ S, f g ≠ 0) → ∃ t ∈ T, f t ≠ 0 := by
  let ev : G → Module.Dual 𝕜 V := fun x =>
    (LinearMap.proj (R := 𝕜) (φ := fun _ : G => 𝕜) x).domRestrict V
  obtain ⟨B, hB, he, hlin⟩ := exists_linearIndependent 𝕜 (ev '' S)
  letI : Finite B := hlin.finite
  letI : Fintype B := Fintype.ofFinite B
  obtain ⟨T, hT, hinj, him⟩ :=
    (show Set.SurjOn ev S B from hB).exists_subset_injOn_image_eq
  have hfin : T.Finite := Set.Finite.of_finite_image (by rw [him]; exact Set.toFinite B) hinj
  have hbnd : T.ncard ≤ Module.finrank 𝕜 V := by
    rw [← hinj.ncard_image, him, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    simpa only [Subspace.dual_finrank_eq] using hlin.fintype_card_le_finrank
  refine ⟨T, hT, hfin, hbnd, ?_⟩
  intro f hf h
  obtain ⟨g, hg, hne⟩ := h
  by_contra hn
  push Not at hn
  let v : V := ⟨f,hf⟩
  have hz : ∀ x ∈ S, f x = 0 := by
    intro x hx
    have hm : ev x ∈ Submodule.span 𝕜 (ev '' T) := by
      rw [him, he]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hall : ∀ u ∈ Submodule.span 𝕜 (ev '' T), u v = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨t, ht, rfl⟩ := hu
        exact hn t ht
      | zero => rfl
      | add _ _ _ _ ih ij => rw [LinearMap.add_apply, ih, ij, add_zero]
      | smul _ _ _ ih => rw [LinearMap.smul_apply, ih, smul_zero]
    exact hall _ hm
  exact hne (hz g hg)

/-- There is one finite table of positive words detecting every test
whose translates stay in the fixed finite-dimensional space V. -/
theorem positive_table (S : Subsemigroup G) (hs : (S : Set G).Nonempty)
    (V : Submodule 𝕜 (G → 𝕜)) [FiniteDimensional 𝕜 V] :
    ∃ T : Set G, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ Module.finrank 𝕜 V ∧
      ∀ f : G → 𝕜, (∀ g, (fun x => f (g*x)) ∈ V) →
        (∃ g ∈ Subgroup.closure (S : Set G), f g ≠ 0) → ∃ t ∈ T, f t ≠ 0 := by
  obtain ⟨T,hT,hfin,hsize,h⟩ := sample_table (S : Set G) V
  refine ⟨T,hT,hfin,hsize,?_⟩
  rintro f hf ⟨g,hg,hg'⟩
  apply h f (by simpa only [one_mul] using hf 1)
  by_contra! hz
  exact hg' (group_vanishing S hs V f hf hz g hg)

end ProjectiveMultipliers
