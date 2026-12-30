module

public import PriceGrid.Boundary

/-!
# A local syndrome instrument with rational signs

We use all sign vectors on the single-check digit alphabet. These are
Walsh columns indexed by the unit vectors in a binary cube. This padding
is larger than necessary but works for alphabets of any size. No root
of unity enters the entries of the unnormalized local matrix.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

def sign : Bool → ℂ
  | false => 1
  | true => -1

@[simp] theorem sign_norm (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

@[simp] theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

private def flipAt {S : Type} [DecidableEq S] (s : S) : Equiv.Perm (S → Bool) :=
  Function.Involutive.toPerm (fun f => Function.update f s (!(f s))) (by
    intro f
    funext t
    by_cases h : t = s <;> simp [h])

theorem walsh_orthogonality {S : Type} [Fintype S] [DecidableEq S] (s t : S) :
    ∑ f : S → Bool, sign (f s) * sign (f t) =
      if s = t then (Fintype.card (S → Bool) : ℂ) else 0 := by
  by_cases h : s = t
  · simp [h]
  rw [ite_eq_right h]
  let F := fun f : S → Bool => sign (f s) * sign (f t)
  have he (f : S → Bool) : F (flipAt s f) = -F f := by
    change sign ((Function.update f s (!(f s))) s) *
      sign ((Function.update f s (!(f s))) t) = _
    simp [F,Ne.symm h]
  have hh := Equiv.sum_comp (flipAt s) F
  simp only [he, Finset.sum_neg_distrib] at hh
  exact neg_eq_self.mp hh

variable {J : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable [Fintype J] (C : AddSubgroup ((j : J) → A j)) (u : J → ℝ)
variable (P : ∀ j, Port (A j))

/-- A reference order is used only to number the members of each syndrome
fiber. The direction used to read boundary digits can be unrelated. -/
abbrev SignTable := ((j : J) → Digit C u j) → Bool
abbrev Outcome := AddChar C ℂ × SignTable C u

def matrix (σ : Outcome C u) (y : (j : J) → A j) : ℂ :=
  if syndrome C P y = σ.1 then sign (σ.2 ((router C u P y).2)) else 0

theorem matrix_entries (σ : Outcome C u) (y : (j : J) → A j) :
    matrix C u P σ y = 0 ∨ matrix C u P σ y = 1 ∨ matrix C u P σ y = -1 := by
  unfold matrix
  split
  · cases σ.2 ((router C u P y).2) <;> simp [sign]
  · exact Or.inl rfl

@[simp] theorem star_matrix (σ : Outcome C u) (y : (j : J) → A j) :
    star (matrix C u P σ y) = matrix C u P σ y := by
  rcases matrix_entries C u P σ y with h|h|h <;> simp [h]

variable [∀ j, Fintype (A j)]

theorem matrix_orthogonality (hu : Function.Injective u) (x y : (j : J) → A j) :
    ∑ σ, star (matrix C u P σ x) * matrix C u P σ y =
    if x = y then (Fintype.card (SignTable C u) : ℂ) else 0 := by
  simp only [star_matrix]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (syndrome C P x)]
  · by_cases hs : syndrome C P y = syndrome C P x
    · have he : (router C u P x).2 = (router C u P y).2 ↔ x = y :=
        ⟨fun h => router_injective C u P hu (Prod.ext hs.symm h),
          fun h => congrArg (fun v => (router C u P v).2) h⟩
      simp only [matrix,hs,ite_true]
      rw [walsh_orthogonality]
      simp only [he, SignTable]
    · have hxy : x ≠ y := fun h => hs (congrArg (syndrome C P) h.symm)
      simp [matrix, hs, hxy]
  · intro z hz
    simp [matrix, hz.symm]

/-- Normalized local Walsh instrument. -/
def instrument (σ : Outcome C u) (y : (j : J) → A j) : ℂ :=
  matrix C u P σ y / (Real.sqrt (Fintype.card (SignTable C u)) : ℂ)

theorem instrument_isometry (hu : Function.Injective u) (x y : (j : J) → A j) :
    ∑ σ, star (instrument C u P σ x) * instrument C u P σ y = if x = y then 1 else 0 := by
  let N := Fintype.card (SignTable C u)
  have hq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp only [instrument, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
    ← Finset.sum_div]
  change (∑ σ, star (matrix C u P σ x) * matrix C u P σ y) /
    ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) = _
  rw [matrix_orthogonality C u P hu, hq]
  split <;> simp [N]

end PhasePrices.Grid
