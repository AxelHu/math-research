import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic

/-! Exact-label minimum substitution in the resonant-clock dimension
formula, with the dimension-gap inequality proved for actual linear rows. -/
noncomputable section
namespace ResonantClocks.LabelPrice

open Module

variable {𝕜 E F X : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- Nullity cannot go down when enlarging the observation's source
subspace. The increase in the image rank is at most the dimension gap. -/
theorem subspace_rank_gap (L : E →ₗ[𝕜] F) {V W : Submodule 𝕜 E} (hVW : V ≤ W) :
    finrank 𝕜 (W.map L) + finrank 𝕜 V ≤ finrank 𝕜 (V.map L) + finrank 𝕜 W := by
  have h₁ := (L.domRestrict V).finrank_range_add_finrank_ker
  have h₂ := (L.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h₁ h₂
  let e : LinearMap.ker (L.domRestrict V) →ₗ[𝕜] LinearMap.ker (L.domRestrict W) :=
    ((Submodule.inclusion hVW).comp (LinearMap.ker (L.domRestrict V)).subtype).codRestrict
      (LinearMap.ker (L.domRestrict W)) fun x => by
      change L (x : E) = 0
      exact x.property
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker (L.domRestrict W) => ((z : W) : E)) h
  have hn := LinearMap.finrank_le_finrank_of_injective he
  omega

/-- The largest observed rank, where the observation varies over all
rows of the actual differential. -/
def maximumRank (D : X → E →ₗ[𝕜] F) (V : Submodule 𝕜 E) : ℕ :=
  ⨆ x : X, finrank 𝕜 (V.map (D x))

theorem rankFamily_bounded (D : X → E →ₗ[𝕜] F) (V : Submodule 𝕜 E) :
    BddAbove (Set.range fun x : X => finrank 𝕜 (V.map (D x))) := by
  refine ⟨finrank 𝕜 V,?_⟩
  rintro _ ⟨x,rfl⟩
  exact Submodule.finrank_map_le (D x) V

/-- Taking the maximum over observation points preserves the precise
dimension-gap inequality. -/
theorem maximum_rank_gap [Nonempty X] (D : X → E →ₗ[𝕜] F)
    {V W : Submodule 𝕜 E} (hVW : V ≤ W) :
    (maximumRank D W : ℝ) ≤ maximumRank D V +
      ((finrank 𝕜 W : ℝ)-finrank 𝕜 V) := by
  have hVWdim : finrank 𝕜 V ≤ finrank 𝕜 W := Submodule.finrank_mono hVW
  have hf (x : X) : finrank 𝕜 (W.map (D x)) ≤
      maximumRank D V+(finrank 𝕜 W - finrank 𝕜 V) := by
    have hx : finrank 𝕜 (V.map (D x)) ≤ maximumRank D V :=
      le_ciSup (rankFamily_bounded D V) x
    have hg := subspace_rank_gap (D x) hVW
    omega
  have h : maximumRank D W ≤ maximumRank D V+(finrank 𝕜 W-finrank 𝕜 V) := ciSup_le hf
  exact_mod_cast (show (maximumRank D W : ℝ) ≤ maximumRank D V +
      ((finrank 𝕜 W - finrank 𝕜 V : ℕ) : ℝ) by exact_mod_cast h)

/-- Once each invariant quotient has its own attained nested
minimum, the global quotient-price minimum can be replaced by the
exact-label rate without changing the value. No optimization over
a finite list of subspaces is assumed. -/
theorem substitute_quotient_minimum [Nonempty X] (D : X → E →ₗ[𝕜] F)
    (test : Submodule 𝕜 E → Prop) (q h : Submodule 𝕜 E → ℝ)
    (quotients : ∀ V, test V →
      ∃ W, test W ∧ V ≤ W ∧
        q V = (finrank 𝕜 W : ℝ)-finrank 𝕜 V+h W ∧
        ∀ T, test T → V ≤ T → q V ≤ (finrank 𝕜 T : ℝ)-finrank 𝕜 V+h T)
    (V : Submodule 𝕜 E) (hV : test V)
    (minimum : ∀ T, test T →
      (maximumRank D V : ℝ)+q V ≤ (maximumRank D T : ℝ)+q T) :
    ∃ W, test W ∧ (maximumRank D V : ℝ)+q V = (maximumRank D W : ℝ)+h W ∧
      ∀ T, test T → (maximumRank D W : ℝ)+h W ≤ (maximumRank D T : ℝ)+h T := by
  have aux (T : Submodule 𝕜 E) (hT : test T) : q T ≤ h T := by
    obtain ⟨_,_,_,_,hT'⟩ := quotients T hT
    simpa using hT' T hT le_rfl
  obtain ⟨W,hW,hVW,hEq,_⟩ := quotients V hV
  have lo : (maximumRank D V : ℝ)+q V ≤ (maximumRank D W : ℝ)+h W :=
    (minimum W hW).trans (add_le_add_right (aux W hW) _)
  have hi : (maximumRank D W : ℝ)+h W ≤ (maximumRank D V : ℝ)+q V := by
    linarith only [maximum_rank_gap D hVW,hEq]
  exact ⟨W,hW,le_antisymm lo hi,fun T hT =>
    hi.trans ((minimum T hT).trans (add_le_add_right (aux T hT) _))⟩

end ResonantClocks.LabelPrice
