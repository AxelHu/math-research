import EntropySlopes.CellSizes

/-!
# Using the small-doubling profile on every earlier level

The input is isolated as a statement about unweighted finite sets.
The earlier-visit bound does not assume any smooth approximation for
the weighted population or its individual positive-mass subsets.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Binary logarithms of all coarse projection sizes of a small-difference
set follow a common integer-slope profile. This is the sole inverse
theorem input to the subsequent finite counting theorem. -/
def ProjectionProfile (f : ℕ → α → G) (d K : ℕ) : Prop :=
  ∀ n (P : Finset α) r, P.Nonempty →
    ((differences (P.image (f n))).card : ℝ) ≤ 2^r * (P.image (f n)).card →
    ∃ b : ℕ, b ≤ K * (d + r + 1) ∧
      Nonempty (Approximation (range n) (fun m => logCount P (f m)) b
        ((K * (d + r + 1) : ℕ) : ℝ))

variable [DecidableEq α] [Fintype α]
variable {f : ℕ → α → G} {μ : α → ℝ} {d K : ℕ}
variable {s δ C w : ℝ} {n r : ℕ} {P : Finset α}

/-- The coefficient of the visit bound is explicit before substituting
the particular loss from the energy extraction. -/
theorem Piece.earlier (hp : Piece μ (f n) (scale s C n) w r P)
    (hμ : ∀ x, 0 ≤ μ x) (hw : 0 < w) (hC : 0 < C)
    (hcap : ∀ i ≤ n, Cap μ (f i) (scale s C i))
    (hcarry : ∀ i j, i ≤ j → Carries (f j) (f i) (2^d))
    (hprofile : ProjectionProfile f d K)
    (hδ : 0 ≤ δ) (hg : Gap s δ)
    (T : Finset ℕ) (hT : T ⊆ range n)
    (F : ℕ → Finset α)
    (hF : ∀ i ∈ T, (((F i).image (f i)).card : ℝ) ≤ 2^(r+r) * (w * scale s C i)) :
    δ * ∑ i ∈ T, mass μ (P ∩ F i) ≤
       (K * (d + (r+r) + 1) : ℕ) *
        (4 * ((d+4*r : ℕ) + (K * (d + (r+r) + 1) : ℕ)) + 8 + 2*δ) * mass μ P := by
  have hm := hp.mass_pos hw
  have hsc := scale_pos s hC n
  obtain ⟨b,hb,⟨A⟩⟩ := hprofile n P (r+r) (hp.nonempty hw)
    (hp.relative hμ hsc.le (hcap n le_rfl))
  let ρ (i : ℕ) := mass μ (P ∩ F i) / mass μ P
  let A' : Approximation T (fun m => logCount P (f m)) b
      ((K * (d + (r+r) + 1) : ℕ) : ℝ) :=
    { value := A.value
      label := A.label
      error := fun i hi => A.error _ (hT hi)
      integer := fun i hi j hj => A.integer _ (hT hi) _ (hT hj) }
  have hs := A'.visit_sum (a := Real.logb 2 (w/C)) (ρ := ρ)
    (u := ((d+4*r : ℕ) : ℝ)) hδ hg (by positivity) (by positivity)
    (fun i _ => (div_le_one hm).mpr (mass_mono hμ inter_subset_left))
    (fun i hi => by
      have hb' := hp.log_lower hμ hw hC (hcap i (mem_range.mp (hT hi)).le)
      exact le_trans (sub_le_sub_left (Nat.cast_le.mpr (by omega : r ≤ d+4*r)) _) hb')
    (fun i hi l h => hp.log_upper hμ hw hC hsc (hcap n le_rfl)
      (hcarry i n (mem_range.mp (hT hi)).le) (hF i hi) h)
  have he : δ * ∑ i ∈ T, mass μ (P ∩ F i) = (δ * ∑ i ∈ T, ρ i) * mass μ P := by
    rw [mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    exact (div_mul_cancel₀ _ hm.ne').symm
  rw [he]
  apply mul_le_mul_of_nonneg_right _ hm.le
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))

end EntropySlopes
