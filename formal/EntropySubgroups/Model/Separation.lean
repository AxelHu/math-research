import EntropySubgroups.Model.Reduction
import EntropySubgroups.Information.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Preserving entropy distance from finite subgroups

For small subgroups we map back to the original group. It suffices that
the image has no larger order and that its quotient identifies every
pair identified in the model. Large subgroups already pay the required
distance through their order alone. The same finite model preserves
all collisions of pairs of sums and permits every circle character to
be extended on the observed signal.
-/

noncomputable section

open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups.Model

variable {Ω G B : Type*} [Fintype Ω] [AddCommGroup G] [AddCommGroup B]

private theorem image_bound (V : AddSubgroup B) [Finite V] (σ : B →+ G) :
    Finite (V.map σ) ∧ Nat.card (V.map σ) ≤ Nat.card V := by
  let f := fun v : V => (⟨σ v.1, AddSubgroup.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩ : V.map σ)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, he⟩ := AddSubgroup.mem_map.mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact ⟨Finite.of_surjective f hf, Nat.card_le_card_of_surjective f hf⟩

private theorem transfer_separation (w : Ω → ℝ) (Y : Ω → G) (Z : Ω → B)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {d : ℝ} (hsep : Separated w Y d)
    (he : discreteEntropy w Z = discreteEntropy w Y)
    (p : ℕ) (hp : exp (2 * d + discreteEntropy w Y) < p) (σ : B →+ G)
    (hsmall : ∀ V : AddSubgroup B, Nat.card V < p → ∀ i j, Z i - Z j ∈ V →
      σ (Z i - Z j) = Y i - Y j) : Separated w Z d := by
  intro V hv
  by_cases hV : Nat.card V < p
  · obtain ⟨hfin, hcard⟩ := image_bound V σ
    have hq := discreteEntropy_le_of_fibres w
      (fun i => QuotientAddGroup.mk' (V.map σ) (Y i))
      (fun i => QuotientAddGroup.mk' V (Z i)) hw (by
        intro i j hij
        simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at hij ⊢
        exact AddSubgroup.mem_map.mpr ⟨Z i - Z j, hij, hsmall V hV i j hij⟩)
    have hc : (0 : ℝ) < Nat.card (V.map σ) := by exact_mod_cast Nat.card_pos
    have hl := log_le_log hc (Nat.cast_le.mpr hcard)
    refine (hsep (V.map σ) hfin).trans ?_
    unfold subgroupGap
    rw [he]
    exact add_le_add hq (div_le_div_of_nonneg_right (sub_le_sub hl le_rfl) (by norm_num))
  · have hl := log_le_log (exp_pos _) (hp.le.trans (Nat.cast_le.mpr (le_of_not_gt hV)))
    rw [log_exp] at hl
    have hq := discreteEntropy_nonneg w (fun i => QuotientAddGroup.mk' V (Z i)) hw hs
    unfold subgroupGap
    rw [he]
    linarith only [hl, hq]

/-- A finite model for any finite list in an arbitrary abelian group.
Both the list and the pair sums keep exactly the same equality relations.
Separation is retained at the prescribed threshold. -/
theorem exists_finite_model (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {d : ℝ} (hsep : Separated w Y d) :
    ∃ (B : Type) (_group : AddCommGroup B) (_finite : Fintype B) (Z : Ω → B),
      (∀ i j, Z i = Z j ↔ Y i = Y j) ∧
      (∀ i j a b, Z i + Z j = Z a + Z b ↔ Y i + Y j = Y a + Y b) ∧
      doubling w Z = doubling w Y ∧ Separated w Z d ∧
      ∀ χ : B →+ AddCircle (1 : ℝ), ∃ ψ : G →+ AddCircle (1 : ℝ),
        ∀ i, ψ (Y i) = χ (Z i) := by
  let H := Submodule.span ℤ (Set.range Y)
  let X := fun i => (⟨Y i, Submodule.subset_span (Set.mem_range_self i)⟩ : H)
  let η := H.subtype.toAddMonoidHom
  have hη : Function.Injective η := H.subtype_injective
  haveI : Module.Finite ℤ H := Module.Finite.span_of_finite ℤ (Set.finite_range Y)
  haveI : AddGroup.FG H := Module.Finite.iff_addGroup_fg.mp inferInstance
  let U : Ω ⊕ (Ω × Ω) → H := Sum.elim X (fun a => X a.1 + X a.2)
  obtain ⟨B, hB, hf, ρ, σ, p, hp, hρ, hσ⟩ :=
    reduce_on U (exp (2 * d + discreteEntropy w Y))
  let Z := fun i => ρ (X i)
  have h1 (i j : Ω) : Z i = Z j ↔ Y i = Y j :=
    (hρ (.inl i) (.inl j)).trans hη.eq_iff.symm
  have h2 (i j a b : Ω) : Z i + Z j = Z a + Z b ↔ Y i + Y j = Y a + Y b := by
    have h := (hρ (.inr (i, j)) (.inr (a, b))).trans hη.eq_iff.symm
    change ρ (X i + X j) = ρ (X a + X b) ↔ η (X i + X j) = η (X a + X b) at h
    simp only [map_add] at h
    exact h
  have he := discreteEntropy_eq_of_fibres w Z Y h1
  have he₂ := discreteEntropy_eq_of_fibres (fun a : Ω × Ω => w a.1 * w a.2)
    (fun a => Z a.1 + Z a.2) (fun a => Y a.1 + Y a.2)
    (fun a b => h2 a.1 a.2 b.1 b.2)
  refine ⟨B, hB, hf, Z, h1, h2, ?_, ?_, ?_⟩
  · unfold doubling gain
    rw [he₂, he]
  · refine transfer_separation w Y Z hw hs hsep he p hp (η.comp σ) ?_
    intro V hv i j hij
    have h := hσ V hv (.inl i) (.inl j) hij
    exact (congrArg η h).trans (map_sub η (X i) (X j))
  · intro χ
    obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℝ))).extension_property_addMonoidHom
      η hη (χ.comp ρ)
    exact ⟨ψ, fun i => DFunLike.congr_fun hψ (X i)⟩

end EntropySubgroups.Model
