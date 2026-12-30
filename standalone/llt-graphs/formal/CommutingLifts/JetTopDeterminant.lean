module
public import CommutingLifts.JetTopRigidity

/-!
# The nonzero invariant on a walk and the obstruction when its prefix test fails
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Match
open Equiv
variable {ι K : Type*} [Fintype ι] [CommRing K]

/-- We transpose the array to use the column-indexed Leibniz formula. -/
def minor (M : ι → ι → K) : K := (Matrix.of fun j i => M i j).det

lemma parity_eval (M : ι → ι → K) :
    eval (parity K) M = minor M := by
  simp only [minor, Matrix.det_apply', eval, parity, Matrix.of_apply]

lemma parity_fixed (x y : ι → ℕ) : Fixed x y (parity K) := by
  intro M _ a b ne _
  rw [parity_eval, parity_eval]
  let P : Matrix ι ι K := Matrix.of fun j i => M i j
  have e : (Matrix.of fun j i => shear M a b i j) =
      P.updateCol a (fun l => P l a + (1 : K) • P l b) := by
    ext j i
    by_cases hi : i = a
    · subst i
      simp [P, shear]
    · rw [Matrix.updateCol_ne hi]
      simp [P, shear, hi]
  unfold minor
  rw [e, Matrix.det_updateCol_add_smul_self _ ne 1]

def point (K : Type*) [CommRing K] (σ : Perm ι) (i j : ι) : K :=
  if j = σ i then 1 else 0

lemma eval_point (σ : Perm ι) (c : Perm ι → K) :
    eval c (point K σ) = c σ := by
  unfold eval
  rw [sum_eq_single σ]
  · simp [point]
  · intro τ _ ne
    have hd : ∃ i, τ i ≠ σ i := by
      by_contra! h
      exact ne (Perm.ext h)
    obtain ⟨i, hi⟩ := hd
    have van : point K σ i (τ i) = 0 := ite_eq_right hi
    rw [prod_eq_zero (mem_univ i) van, mul_zero]
  · simp

lemma parity_nonzero [Nontrivial K] {x y : ι → ℕ} (h : Prefix x y) :
    ∃ M : ι → ι → K, Valid x y M ∧ eval (parity K) M ≠ 0 := by
  obtain ⟨σ, fit⟩ := (prefix_iff x y).mp h
  refine ⟨point K σ, ?_, ?_⟩
  · intro i j e
    by_cases h : j = σ i
    · rw [h]
      exact fit _
    · exact False.elim (e (ite_eq_right h))
  · rw [eval_point]
    intro van
    have hp := parity_square (K := K) σ
    rw [van, zero_mul] at hp
    exact zero_ne_one hp

theorem prefix_classification [Nontrivial K] (x y : ι → ℕ) :
    Prefix x y ↔ ∃ c : Perm ι → K, Fixed x y c ∧
      ∃ M : ι → ι → K, Valid x y M ∧ eval c M ≠ 0 := by
  constructor
  · intro h
    exact ⟨_, parity_fixed _ _, parity_nonzero h⟩
  · rintro ⟨c, _, M, hv, nonzero⟩
    exact of_not_not fun h => nonzero (no_prefix h c M hv)

theorem normalized {x y : ι → ℕ} {c : Perm ι → K} (fix : Fixed x y c)
    {σ : Perm ι} (fit : Fits x y σ)
    (one : eval c (point K σ) = parity K σ)
    (M : ι → ι → K) (hv : Valid x y M) : eval c M = minor M := by
  rw [eval_point] at one
  rw [determinant fix fit M hv, one, parity_square, one_mul]
  rfl
end Match

end JetTop

end
end CommutingLifts
