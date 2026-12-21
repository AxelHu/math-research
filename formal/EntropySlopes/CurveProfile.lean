import EntropySlopes.AffinePieces
import EntropySlopes.Signal
import EntropySlopes.WeakThird

/-!
# From noise data on uniform sets to weak one-third

All entropies in this interface use base two. In the paper the curve
for D uses independent signals uniform on 2^(-n) D and its reflection.
The analytic construction of those curves is a hypothesis. Neither
a rounded profile nor an additive inverse theorem is assumed here.
-/

noncomputable section

open Finset Real

namespace EntropySlopes

/-- The analytic data are only required for uniform finite lattice laws.
The first bound is the terminal entropy comparison for the difference.
The second is the Gaussian versus dyadic entropy comparison. -/
def HasNoiseData (d B : ℕ) : Prop :=
  ∀ n (D : Finset (Fin d → ℤ)), D.Nonempty → ∃ A : NoiseCurve d,
    (∀ t, A.deficit t - A.deficit 0 ≤
      logb 2 (differences D).card - logb 2 D.card) ∧
    (∀ m ≤ n, |labelEntropy D (dyad (signal n) m) - A.entropy m| ≤ (B:ℝ)*d)

variable {d B : ℕ}

theorem log_differences {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} {r : ℕ} (hD : D.Nonempty)
    (hr : ((differences D).card : ℝ) ≤ 2^r * D.card) :
    logb 2 (differences D).card - logb 2 D.card ≤ r := by
  have hd : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hD)
  have hΔ := lt_of_lt_of_le hd (Nat.cast_le.mpr (card_le_differences D))
  have hg := (Real.logb_le_logb (b := 2) (by norm_num) hΔ (by positivity)).mpr hr
  rw [logb_mul (by positivity) hd.ne',log_power_two] at hg
  linarith

variable {α : Type*}

theorem HasNoiseData.profile (ha : HasNoiseData d B) (X : α → Fin d → ℝ) :
    ProjectionProfile (dyad X) d (B + 9000) := by
  intro n P r hp hD
  obtain ⟨A,hu,hc⟩ := ha n _ (hp.image (dyad X n))
  have h (t : ℝ) := (hu t).trans (log_differences (hp.image (dyad X n)) hD)
  have hq (m : ℕ) (hm : m ∈ range n) :
      |logCount P (dyad X m) - A.entropy m| ≤ (d+r:ℕ) + (B:ℝ)*d := by
    have he := (mem_range.mp hm).le
    have hs := abs_le.mp (labelEntropy_coarse hp he hD)
    have ht := abs_le.mp (hc m he)
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨a⟩ := A.approximates n h hq
  refine ⟨A.variation (8*n) + 1,?_,⟨⟨a.value,a.label,?_,a.integer⟩⟩⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    nlinarith [A.variation_bound h (8*n),Nat.cast_nonneg (α := ℝ) d,
      Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) B]
  · intro i hi
    apply (a.error i hi).trans
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) r,
      Nat.cast_nonneg (α := ℝ) B]

variable [DecidableEq α] [Fintype α]
variable {μ : α → ℝ} {N : ℕ} {s δ C p : ℝ}

/-- The full finite counting assertion, conditional only on the
two-noise analytic data, for an arbitrary weighted population. -/
theorem HasNoiseData.weak_third (ha : HasNoiseData d B) {X : α → Fin d → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hp : 0 < p) (hC : 0 < C)
    (hcap : ∀ i ≤ N, Cap μ (dyad X i) (scale s C i))
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    δ * p * ((range (N+1)).filter fun i =>
      p^3 ≤ cellEnergy μ (dyad X i) (scale s C i) univ).card ≤
      888 * mass μ univ * (budget d (B+9000))^2 :=
  dyadic_weak_third hμ hp hC hcap (ha.profile X) hδ hd hg

end EntropySlopes
