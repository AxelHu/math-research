import ConditionalPowers.OriginalReturnGrid
import ConditionalPowers.OriginalReturnMarginals

/-! The finite-depth entropy bound before division by depth. This
is computed under the actual weighted product law, not a formal
distribution over distinct geometric cylinders. -/

noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace ConditionalPowers.OriginalReturnInformation
open OriginalSourceFamilies OriginalReturnClass OriginalReturnWeights OriginalCanonicalCodes
open EntropyObservations EntropyFromLabels BlockGridGeometry GridJump

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Base F}
  {n m : ℕ} {C t D U : ℝ} {aux : Fin (n+1) → Block S}
  {x : Fin m → Space S} {w : Fin (n+m+1) → Block S}
  {V : Submodule ℝ (Space S)} {J : Type} [Fintype J]
  {Q : Space S →L[ℝ] (J → ℝ)}

theorem observed_bound (q : QuotientBounds V Q U D) {y : Space S} (hy : y ∈ carrier S) :
    ‖Q y‖ ≤ U*S.R := by
  obtain ⟨z,rfl⟩ := hy
  exact (Q.le_opNorm _).trans
    (mul_le_mul q.norm (S.radius z) (norm_nonneg _) ((norm_nonneg Q).trans q.norm))

theorem address_continuous (w : Fin (n+m+1) → Block S) : Continuous (address w) := by
  letI : ∀ i, CompleteSpace (S.T i) := fun _ => FiniteDimensional.complete ℝ _
  obtain ⟨q,hq,hq',h⟩ := uniform w
  exact (system _ (blockShift w) hq hq' h).1

def uncertainty (J : Type) [Fintype J] (C U D : ℝ) : ℕ :=
  (2*⌈U*(2*C+2*D)⌉₊+1)^Fintype.card J

variable [DecidableEq J]

theorem lower (h : Dictionary S C t aux x w) (ht : 1 < t) (hc : 0 ≤ C)
    (q : Measure (Fin (n+m+1))) [IsProbabilityMeasure q]
    {p : Fin m → ℝ} (hp : ∀ b, 0 < p b)
    (hm : ∀ b, q {tags n m (.inr b)} = ENNReal.ofReal ((1-1/t)*p b))
    (inv : Preserved S V) (geom : QuotientBounds V Q U D) (L : ℕ) :
    let R := U*S.R
    let H₀ := ∑ j, sh (labelMass p (grid Q R t ∘ x) j)
    L * ((1-1/t)*H₀ - log (uncertainty J C U D + 1)) ≤
      H (stream q) (Q ∘ address w) R (L*(t+C)) := by
  classical
  intro R H₀
  let f := grid Q R t ∘ x
  let g := grid Q R (L*(t+C)) ∘ address w
  have hb (z) : ‖Q (address w z)‖ ≤ R :=
    observed_bound geom (block_inside w (mem_range_self _))
  have obs : Resolves w V (t+C) (2*D) L g :=
    fun z z' eq => grid_lift geom (hb z) (hb z') eq
  have mg : Measurable g := (observe_measurable _).comp
    ((Q.continuous.comp (address_continuous w)).measurable.const_smul (exp (L*(t+C))))
  have gain := chain h (zero_lt_one.trans ht) hc (mul_nonneg (by norm_num) geom.nonneg)
    inv (budget geom x C R t) q L g mg obs
  exact (mul_le_mul_of_nonneg_left (sub_le_sub
    (marked_entropy n q f ht hp hm) le_rfl) (Nat.cast_nonneg L)).trans gain

end ConditionalPowers.OriginalReturnInformation
