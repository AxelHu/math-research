import PrimeObstruction.Matchings
import PrimeObstruction.Leading

/-!
# From three simultaneous labels to an integral obstruction

The permutation hypotheses force agreement of the columns of the
alternating form on each diagonal. We then apply divided differences.
-/

noncomputable section
namespace PrimeObstruction.MatchingData

open MvPolynomial Finset
variable {σ R : Type*} [DecidableEq σ] [CommRing R] [IsDomain R]
variable (M : MatchingData σ R)

theorem triple (h₂ : (2 : R) ≠ 0) (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    {i j l : σ} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (e : r (X i) = r (X j)) (e' : r (X j) = r (X l)) (h : σ) :
    r (M.B h i) = r (M.B h j) := by
  have a := M.paired r hij hij rfl rfl
  have b := M.paired r hij hjl e e'
  have c := M.paired r hij hil.symm (e.trans e') e.symm
  have d := M.paired r hij hij.symm e e.symm
  have f := M.paired r hij hjl.symm (e.trans e') rfl
  have g := M.paired r hij hil rfl e'
  rw [M.skew i j] at d
  rw [M.skew j l] at f
  rw [M.skew l i] at g
  simp only [map_add, map_sub, map_neg] at a b c d f g
  have ht : r (M.D i j) + r (M.D j l) + r (M.D l i) = 0 := by
    have ht₂ : (2 : MvPolynomial σ R) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using (C_injective σ R).ne h₂
    apply mul_left_cancel₀ ht₂
    linear_combination a + b + c - d - f - g
  by_cases h₁ : h = i
  · subst h
    simp only [B, M.diagonal, map_add, map_zero]
    linear_combination c - f - ht
  by_cases h₃ : h = j
  · subst h
    simp only [B, M.diagonal, M.skew i j, map_add, map_neg, map_zero]
    linear_combination b - g - ht
  exact M.outside r h₁ h₃ e

theorem agree {s : Finset σ} {t : ℕ} (hs : t + 1 < s.card) (h₂ : (2 : R) ≠ 0)
    (hd : ∀ h, Below s (M.B h) t) (h : σ) : Compatible s (M.B h) := by
  intro i hi j hj hij
  let U := (s.erase i).erase j
  have hu : U.card = s.card - 2 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩),
      card_erase_of_mem hi]
    omega
  have heq : merge i j (X i : MvPolynomial σ R) = merge i j (X j) := by
    simp [hij.symm]
  rw [← sub_eq_zero, ← map_sub]
  by_cases ht : t = 0
  · have hz : ∀ k ∈ s, M.B h k = 0 := by
      intro k hk
      by_contra hne
      have := hd h k hk hne
      omega
    simp [hz i hi, hz j hj]
  have hdeg : ∀ k ∈ s, (M.B h k).totalDegree < t := by
    intro k hk
    by_cases hz : M.B h k = 0
    · rw [hz, totalDegree_zero]
      omega
    exact hd h k hk hz
  apply vanish_many (s := U) (j := j) (by simp [U])
  · apply lt_of_le_of_lt (degree_merge _ _ _)
    apply lt_of_le_of_lt (totalDegree_sub _ _)
    have hh := max_lt (hdeg i hi) (hdeg j hj)
    omega
  intro l hl
  obtain ⟨hlj, hli⟩ := mem_erase.mp hl
  have hil := (mem_erase.mp hli).1.symm
  let r := (merge (R := R) l j).comp (merge i j)
  have hp : r (X i) = r (X j) := congrArg (merge l j) heq
  have hq : r (X j) = r (X l) := by
    simp [r, hij.symm, hil.symm, hlj.symm]
  change r _ = 0
  rw [map_sub, M.triple h₂ r hij hil hlj.symm hp hq, sub_self]


/-- An Euler identity with the prescribed coefficient forces divisibility
at every degree below the size of the alphabet. -/
theorem universal [Fintype σ] {t : ℕ} (hs : t + 1 < Fintype.card σ)
    (h₂ : (2 : R) ≠ 0) (d k : R)
    (hd : ∀ h, Below univ (M.B h) t)
    (he : ∀ i, C k * X i ^ t = (∑ h, X h * M.B h i) + C d * M.O i) :
    d ∣ k := by
  have hcard : t + 1 < (univ : Finset σ).card := by simpa using hs
  apply divides_scalar (Nat.lt_trans (Nat.lt_succ_self t) hcard) d k X M.B M.O
    (M.agree hcard h₂ hd) hd _ (fun i _ => he i)
  intro i _ j _ hij
  apply M.first
  simp [hij.symm]

end PrimeObstruction.MatchingData
