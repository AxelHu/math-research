import RareLevels.Partition
import RareLevels.Hinge

/-!
The integrated cone estimate. Scale the measure by the reciprocal of
the common Fréchet moment. The first mean and positive hinge moments
are the distributional input. The region data describe the chosen rare
winner and grouped coefficients on that region.
-/

noncomputable section
namespace RareLevels
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable {p q A l : ℝ} {r : Ω → K} {Y : J → Ω → ℝ} {X F : Ω → ℝ}
variable {s : J → I → ℝ} {d : K → J → I → ℝ} {w : J → ℝ}

theorem cone_bound (hpq : p.HolderConjugate q) (hq : 2 ≤ q)
    (ha : 0 ≤ A) (hA : A^q ≤ 1)
    (hl : 0 < l) (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ c, MeasurableSet {ω | r ω = c})
    (hx : ∀ ω, 0 ≤ X ω) (hX : Integrable X μ)
    (hy : ∀ j ω, 0 ≤ Y j ω) (hY : ∀ j, Integrable (Y j) μ)
    (hs : ∀ j i, 0 ≤ s j i) (hd : ∀ c j i, 0 ≤ d c j i)
    (hf : ∀ ω, F ω = localValue A s (d (r ω)) (X ω) (fun j => Y j ω))
    (hF : Integrable F μ)
    (hfirst : (∫ ω, X ω ∂μ) = l^(1/p))
    (hhinge : ∀ j i, 0 < s j i →
      (∫ ω, hinge (s j i) (X ω) (Y j ω) ∂μ) =
        (l * s j i ^ p + w j)^(1/p) - s j i * l^(1/p))
    (h₀ : ∀ c, ∑ j, firstLoss p q A (s j) (d c j) ≤ A)
    (hc : ∀ c, (A - ∑ j, firstLoss p q A (s j) (d c j))^q +
      ∑ j, (assigned p q A (s j) (d c j))^q ≤ 1) :
    (∫ ω, F ω ∂μ)^p ≤
      (l^(1/p) + (1/p)*l^(1/p-1)*q^(p-1)*(∑ j, countPos (s j) * w j))^p +
        (regionSum p μ r Y)^p := by
  let b (c : K) (j : J) := residual p q A (s j) (d c j)
  have hb (c : K) (j : J) : 0 ≤ b c j := residual_nonneg _ _ _ _ _
  have hB (c : K) : ∑ j, b c j ^ q ≤ 1-A^q :=
    full_deletion hpq hq ha hs (hd c) (h₀ c) (hc c)
  have h₁ := partition_bound hpq hr hy hY hb hB
  let t (j : J) := 1/p * l^(1/p-1)*w j
  have h₂ (j : J) (i : I) (hi : 0 < s j i) :
      (∫ ω, hinge (s j i) (X ω) (Y j ω) ∂μ) ≤ t j * s j i ^ (1-p) := by
    rw [hhinge j i hi]
    exact hinge_moment hpq hl hi (hw j)
  have h₃ := charge_all hpq ha hX hY hs h₂
  have h₄ := (((Below.exact hX).scale ha).add h₃).add h₁
  have h₅ : 0 ≤ ∫ ω, F ω ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ F ω
    rw [hf ω,localValue]
    exact add_nonneg (mul_nonneg ha (hx ω))
      (sum_nonneg fun j _ => sum_nonneg fun i _ =>
        mul_nonneg (hd _ j i) (le_max_right _ _))
  have h₆ := h₄.lower hF fun ω => by
    rw [hf ω]
    exact local_bound p q A hs _ (hx ω) (fun j => hy j ω)
  have h₇ : 0 ≤ ∑ j, countPos (s j) * w j :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
  have hp := hpq.pos
  have hq₀ := hpq.symm.pos
  apply two_term hpq ha hA (by positivity) (regionSum_nonneg p μ r hy) h₅
  apply h₆.2.trans
  rw [hfirst]
  have ht : ∑ j, countPos (s j) * t j =
      1/p * l^(1/p-1) * (∑ j, countPos (s j) * w j) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold t
    ring
  rw [ht]
  exact le_of_eq (by ring)

end RareLevels
