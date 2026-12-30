import PrimeObstruction.ExpIntegral
import PrimeObstruction.ExpExpand

/-!
# Universal integral character

At degrees 0 through c this is the exponential of
L_c ∑ᵢ rᵢ log(1+Xᵢ). The same character works for every balanced
projection, including projections onto infinite alphabets.
-/

noncomputable section
namespace PrimeObstruction.Series

open Finset Exp

variable {ι : Type*} [f₀ : Fintype ι] {c : ℕ}

/-- Integral truncation. Coefficients above the cutoff are set to zero. -/
def exponential (hc : 0 < c) (r : ι → ℤ) (l : Tests ι) : ℤ :=
  if hl : l.length ≤ c then Classical.choose (total_whole hc r l hl) else 0

lemma exponential_cast (hc : 0 < c) (r : ι → ℤ) (l : Tests ι) (hl : l.length ≤ c) :
    (exponential hc r l : ℚ) = total (logarithm c r) c l := by
  rw [exponential, dif_pos hl]
  exact Classical.choose_spec (total_whole hc r l hl)

theorem exponential_character (hc : 0 < c) (r : ι → ℤ) :
    Character c (exponential hc r) := by
  constructor
  · apply Int.cast_injective (α := ℚ)
    rw [exponential_cast hc r [] (by simp), total_unit (logarithm_nil c r), Int.cast_one]
  · intro s t h
    apply Int.cast_injective (α := ℚ)
    rw [mix_cast (exponential_cast hc r) s t h, Int.cast_mul,
      exponential_cast hc r s (by omega), exponential_cast hc r t (by omega)]
    exact total_product (logarithm_primitive c r) (logarithm_nil c r) s t h
  · intro f de s t v h
    obtain rfl := Subsingleton.elim f f₀
    apply Int.cast_injective (α := ℚ)
    have e : ∀ w : ι → ℤ, (s ++ w::t).length ≤ c := by
      intro w
      simp only [List.length_append, List.length_cons]
      omega
    rw [exponential_cast hc r _ (e v), Int.cast_sum]
    have he := ((logarithm_expands c r).truncated c) s t v
    rw [he]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, exponential_cast hc r _ (e _)]
    rfl

theorem exponential_linear (hc : 0 < c) (r : ι → ℤ) (v : ι → ℤ) :
    exponential hc r [v] = (multiplier c : ℤ) * ∑ i, r i * v i := by
  apply Int.cast_injective (α := ℚ)
  rw [exponential_cast hc r [v] (by simpa using hc),
    total_linear (logarithm_nil c r) hc, logarithm_formula]
  simp [moment]

theorem exponential_balanced {Q : Type*} (hc : 0 < c) {r : ι → ℤ}
    {π : ι → Q} (h : Balanced r π) (l : Tests Q) (hne : l ≠ [])
    (hl : l.length ≤ c) : exponential hc r (l.map (fun v => v ∘ π)) = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [exponential_cast _ _ _ (by simpa using hl), total_balanced c h l hne, Int.cast_zero]

/-- One integral character realizes the required vector and vanishes on
    every nonempty balanced projected test up to the cutoff. -/
theorem exists_exponential_character {Q : Type*} (hc : 0 < c) (r : ι → ℤ) :
    ∃ F : List (ι → ℤ) → ℤ, Character c F ∧
      (∀ v, F [v] = (multiplier c : ℤ) * ∑ i, r i * v i) ∧
      (∀ π : ι → Q, Balanced r π → ∀ l : List (Q → ℤ), l ≠ [] → l.length ≤ c →
        F (l.map (fun v => v ∘ π)) = 0) :=
  ⟨exponential hc r, exponential_character hc r, exponential_linear hc r,
    fun _ h => exponential_balanced hc h⟩

end PrimeObstruction.Series
