import TrigonometricGaps.SquaresSharp
import TrigonometricGaps.Separated

/-!
Exactly which square blocks attain the maximum of the prefix bounds?
Only one square and the close two-square progressions can do so.
-/

noncomputable section
open Real Set

namespace TrigonometricGaps.Squares

variable {N K j : ℕ}

private theorem block_subset (N K : ℕ) :
    range (spectrum (block N K)) ⊆ range (ordered N K) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨l,hl,he⟩ := mem_block.mp i.property
  exact ⟨⟨l,Nat.lt_succ_of_le hl⟩, by simp [spectrum,ordered,← he]⟩

theorem ordered_eq (hN : 1 ≤ N) (K : ℕ) :
    Dual.M (spectrum (block N K)) = Dual.M (ordered N K) := by
  letI := (nonempty_block N K).to_subtype
  exact le_antisymm (Pairs.mono (spectrum_pos (subset_block hN K))
    (ordered_pos hN) (block_subset N K)) (ordered_le hN le_rfl)

/-- Every additional square must have a representative in any sharp prefix. -/
private theorem residue (hN : 1 ≤ N) (hj : j ≤ K)
    (he : Dual.M (spectrum (block N K)) =
      ((j : ℝ)+1)/((N : ℝ)^2 + ((N : ℝ)+j)^2)) (r : ℕ) (hr : r ≤ K) :
    ∃ i : Fin (j+1), ∃ k : ℤ, ((N : ℝ)+r)^2 =
      ((N : ℝ)+i.val)^2 + k*((N : ℝ)^2 + ((N : ℝ)+j)^2) := by
  letI := (nonempty_block N K).to_subtype
  have hle (i : Fin (j+1)) :
      ordered N j i + ordered N j i.rev ≤ (N : ℝ)^2 + ((N : ℝ)+j)^2 := by
    rw [← sub_nonneg, pair_deficit]
    positivity
  have hs := (Pairs.selection (ordered_strictMono N j) (ordered_pos hN) hle
    (spectrum_pos (subset_block hN K)) (subrange N hj)).2
  rw [Nat.cast_add,Nat.cast_one] at hs
  have hm : (N+r)^2 ∈ block N K := mem_block.mpr ⟨r,hr,rfl⟩
  simpa only [spectrum,ordered,Nat.cast_pow,Nat.cast_add] using
    (hs.mp he).2.2 ⟨_,hm⟩

private theorem small_comparison (hN : 2 ≤ N) :
    2 * (N : ℝ) + 1 ≤ 2 * (N : ℝ)^2 ∧
    4 * (N : ℝ) + 4 < (N : ℝ)^2 + ((N : ℝ)+1)^2 := by
  have h : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  constructor <;> nlinarith

private theorem zero_strict (hN : 1 ≤ N) (hK : 1 ≤ K) :
    (1 : ℝ)/((N : ℝ)^2 + (N : ℝ)^2) < Dual.M (spectrum (block N K)) := by
  rcases eq_or_lt_of_le hN with rfl|hn
  · have hl := pair_lower (le_refl 1) (Nat.zero_le K)
    norm_num at hl ⊢
    refine lt_of_le_of_ne hl ?_
    intro he
    obtain ⟨i,k,hk⟩ := residue (le_refl 1) (Nat.zero_le K)
      (by norm_num; exact he.symm) 1 hK
    have hi : i.val = 0 := by omega
    rw [hi] at hk
    norm_num at hk
    have eq : (4 : ℤ) = 1 + k * 2 := by exact_mod_cast hk
    omega
  · have hl := pair_lower hN hK
    rw [Nat.cast_one] at hl
    apply lt_of_lt_of_le _ hl
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 2 ≤ (N : ℝ) by exact_mod_cast (show 2 ≤ N by omega)]

private theorem one_strict (hN : 1 ≤ N) (hK : 2 ≤ K) :
    (1+1 : ℝ)/((N : ℝ)^2 + ((N : ℝ)+1)^2) < Dual.M (spectrum (block N K)) := by
  rcases eq_or_lt_of_le hN with rfl|hn
  · have hl := zero_strict (le_refl 1) (show 1 ≤ K by omega)
    exact lt_trans (by norm_num) hl
  · have hK' : 1 ≤ K := by omega
    have hl := pair_lower hN hK'
    rw [Nat.cast_one] at hl
    refine lt_of_le_of_ne hl ?_
    intro he
    obtain ⟨i,k,hk⟩ := residue hN hK' (by simpa using he.symm) 2 hK
    have hi : (i.val : ℝ) ≤ 1 := by exact_mod_cast (show i.val ≤ 1 by omega)
    have h₁ : (N : ℝ)^2 ≤ ((N : ℝ)+i.val)^2 :=
      pow_le_pow_left₀ (by positivity) (by simp) 2
    have h₂ : ((N : ℝ)+i.val)^2 < ((N : ℝ)+2)^2 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith)
    have h₃ := (small_comparison (show 2 ≤ N by omega)).2
    have hL : (0 : ℝ) < (N : ℝ)^2 + ((N : ℝ)+1)^2 := by positivity
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at hk
    rcases le_or_gt k 0 with h|h
    · have h' : (k : ℝ) ≤ 0 := by exact_mod_cast h
      linarith [mul_nonpos_of_nonpos_of_nonneg h' hL.le]
    · have h' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [mul_le_mul_of_nonneg_right h' hL.le]

private theorem one_value (hN : 2 ≤ N) :
    Dual.M (spectrum (block N 1)) =
      (1+1 : ℝ)/((N : ℝ)^2 + ((N : ℝ)+1)^2) := by
  have h : 1 ≤ N := by omega
  have he : ordered N 1 =
      Progression.freq 1 ((N : ℝ)^2) (2*(N : ℝ)+1) := by
    funext i
    fin_cases i <;> norm_num [ordered,Progression.freq]
    ring
  rw [ordered_eq h, he, (Progression.value 1 (by positivity) (by positivity)).2.mpr
    (Or.inr (small_comparison hN).1)]
  push_cast
  ring

theorem prefix_eq_iff (hN : 1 ≤ N) (K : ℕ) :
    Dual.M (spectrum (block N K)) = maxPrefix N K ↔ K = 0 ∨ K = 1 ∧ 2 ≤ N := by
  constructor
  · intro he
    by_cases hK : K = 0
    · exact Or.inl hK
    right
    obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
      (fun j => ((j : ℝ)+1)/((N : ℝ)^2 + ((N : ℝ)+j)^2))
    have hj' : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have eq := he.trans hmax
    have h1 : 1 ≤ K := by omega
    rcases j with _|j
    · exact False.elim ((zero_strict hN h1).ne' (by simpa using eq))
    rcases j with _|j
    · rw [Nat.cast_one] at eq
      by_cases h2 : 2 ≤ K
      · exact False.elim ((one_strict hN h2).ne' eq)
      refine ⟨by omega, ?_⟩
      by_contra! h
      have hh : N = 1 := by omega
      subst N
      have := zero_strict hN h1
      norm_num [eq] at this
    · exact False.elim ((pair_strict hN hj' (by omega)).ne' eq)
  · rintro (rfl|⟨rfl,h⟩)
    · apply le_antisymm _ (prefix_max hN 0).2
      have hu := (upper hN 0).trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by norm_num))
      refine hu.trans (le_trans ?_ (Finset.le_sup' _ (show 0 ∈ Finset.range (0+1) by simp)))
      push_cast
      ring_nf
      exact le_rfl
    · apply le_antisymm _ (prefix_max hN 1).2
      rw [one_value h]
      refine le_trans ?_ (Finset.le_sup' _ (show 1 ∈ Finset.range (1+1) by simp))
      simp

/-- A frequency count of order N gives a gap of order 1/N.
The continuous maximizer of the leading lower bound is √2 N. -/
theorem long_lower (hN : 1 ≤ N) (hK : ⌊√2 * N⌋₊ ≤ K) :
    (√2 - 1) / (2 * N) ≤ Dual.M (spectrum (block N K)) := by
  let j := ⌊√2 * N⌋₊
  have hj : (j : ℝ) ≤ √2 * N := Nat.floor_le (by positivity)
  have hu : √2 * N < j + (1 : ℝ) := Nat.lt_floor_add_one _
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ N + (j : ℝ))
    (add_le_add_right hj (N : ℝ)) 2
  apply le_trans _ (pair_lower hN hK)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (√2 - 1) * ((N : ℝ)^2 + ((N : ℝ)+√2*N)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsq _) (sub_nonneg.mpr hs)
    _ = (√2 * N) * (2 * (N : ℝ)) := by
      linear_combination ((N : ℝ)^2 * (√2 + 1)) * hr
    _ ≤ _ := mul_le_mul_of_nonneg_right hu.le (by positivity)

end TrigonometricGaps.Squares
