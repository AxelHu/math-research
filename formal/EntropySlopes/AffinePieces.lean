import EntropySlopes.Variation
import EntropySlopes.VisitCount

/-!
# A common collection of affine pieces on the observed levels

The label of a level is the cumulative variation of the rounded slopes
up to its left endpoint. Equal labels force the same slope on every
intervening eighth-bit interval.
-/

open Finset

noncomputable section

namespace EntropySlopes
namespace NoiseCurve

variable {d : ℕ} (A : NoiseCurve d) {r : ℝ}

def total (N : ℕ) := ∑ i ∈ range N, (A.step i : ℝ)

theorem variation_mono : Monotone A.variation :=
  monotone_nat_of_le_succ fun i => by
    simp only [variation, sum_range_succ]
    omega

theorem equal_step {i j : ℕ} (hij : i ≤ j)
    (h : A.variation i = A.variation j) :
    A.step j = A.step i ∧ A.total j - A.total i = A.step i * ((j:ℝ)-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have he : A.variation i = A.variation j :=
      le_antisymm (A.variation_mono hj) ((A.variation_mono (Nat.le_succ j)).trans_eq h.symm)
    obtain ⟨hs,ht⟩ := ih he
    have hv : A.variation (j+1) = A.variation j + (A.step (j+1) - A.step j).natAbs :=
      sum_range_succ _ _
    have hk : A.step (j+1) = A.step j := by omega
    refine ⟨hk.trans hs,?_⟩
    rw [show A.total (j+1) = A.total j + (A.step j:ℝ) from sum_range_succ _ _,
        hs, Nat.cast_succ]
    linarith

/-- A real-valued approximation at integer levels in bits. -/
def affine (j : ℕ) := A.entropy 0 + A.total (8*j) / 8

def tag (N i : ℕ) : Fin (A.variation (8*N) + 1) :=
  ⟨min (A.variation (8*i)) (A.variation (8*N)), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem affine_eq {i j : ℕ} (hij : i ≤ j)
    (h : A.variation (8*i) = A.variation (8*j)) :
    A.affine j - A.affine i = (A.step (8*i):ℝ) * ((j:ℝ)-i) := by
  have he := (A.equal_step (Nat.mul_le_mul_left _ hij) h).2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he
  unfold affine
  linarith

theorem tag_slope {N i j : ℕ} (hi : i ∈ range N) (hj : j ∈ range N)
    (ht : A.tag N i = A.tag N j) :
    ∃ k : ℤ, A.affine j - A.affine i = (k:ℝ) * ((j:ℝ)-i) := by
  have he := congrArg Fin.val ht
  have hv : A.variation (8*i) = A.variation (8*j) := by
    simp only [tag, min_eq_left (A.variation_mono
      (Nat.mul_le_mul_left 8 (mem_range.mp hi).le)), min_eq_left (A.variation_mono
      (Nat.mul_le_mul_left 8 (mem_range.mp hj).le))] at he
    exact he
  rcases le_total i j with h | h
  · exact ⟨A.step (8*i), A.affine_eq h hv⟩
  · exact ⟨A.step (8*j), by linarith only [A.affine_eq h hv.symm]⟩

theorem affine_close (h : ∀ t, A.deficit t - A.deficit 0 ≤ r) (j : ℕ) :
    |A.entropy j - A.affine j| ≤ 8*d + 528*r := by
  let f (i : ℕ) := A.entropy (left (i+2))
  have hs : ∑ i ∈ range (8*j), A.mean (i+2) = 8*(A.entropy j - A.entropy 0) := by
    have he (i : ℕ) : A.mean (i+2) = 8 * (f (i+1) - f i) := rfl
    simp_rw [he]
    rw [← mul_sum, sum_range_sub, show f 0 = A.entropy 0 by simp [f,left]]
    have hh : f (8*j) = A.entropy j := by
      unfold f left
      congr 1
      push_cast
      ring
    rw [hh]
  have hb : |∑ i ∈ range (8*j), (A.mean (i+2) - (A.step i:ℝ))| ≤
      64*d + 4224*r :=
    (abs_sum_le_sum_abs _ _).trans (A.error_total h (8*j))
  rw [sum_sub_distrib, hs] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  unfold affine total
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂]

theorem approximates {H : ℕ → ℝ} {e : ℝ} (N : ℕ)
    (h : ∀ t, A.deficit t - A.deficit 0 ≤ r)
    (hc : ∀ i ∈ range N, |H i - A.entropy i| ≤ e) :
    Nonempty (Approximation (range N) H (A.variation (8*N) + 1) (e + 8*d + 528*r)) := by
  refine ⟨⟨A.affine,A.tag N,?_,fun _ hi _ hj ht => A.tag_slope hi hj ht⟩⟩
  intro i hi
  have h₁ := abs_le.mp (hc i hi)
  have h₂ := abs_le.mp (A.affine_close h i)
  apply abs_le.mpr
  constructor <;> linarith

end NoiseCurve
end EntropySlopes
