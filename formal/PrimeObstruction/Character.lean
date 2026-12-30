import PrimeObstruction.Denominator

/-!
# Group-like coefficients through a finite degree
-/

noncomputable section
namespace PrimeObstruction.Series

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Merge two ordered lists, allowing a pair to occupy one position. -/
def quasi (F : List (ι → R) → R) : List (ι → R) → List (ι → R) → R
  | [], l => F l
  | x::s, [] => F (x::s)
  | x::s, y::t =>
      quasi (fun l => F (x::l)) s (y::t) +
      quasi (fun l => F (y::l)) (x::s) t +
      quasi (fun l => F ((x*y)::l)) s t
termination_by s t => s.length + t.length

/-- Coefficients indexed by linear tests of individual letters. -/
structure Character (c : ℕ) (F : List (ι → ℤ) → ℤ) : Prop where
  unit : F [] = 1
  product : ∀ (s t : List (ι → ℤ)), s.length + t.length ≤ c →
    quasi F s t = F s * F t
  expand [Fintype ι] [DecidableEq ι] : ∀ (s t : List (ι → ℤ)) (v : ι → ℤ),
    s.length + t.length + 1 ≤ c →
      F (s ++ v::t) = ∑ i, v i * F (s ++ (fun j => if j = i then 1 else 0)::t)

def Balanced {Q : Type*} [Fintype ι] (r : ι → ℤ) (π : ι → Q) : Prop :=
  ∀ v : Q → ℤ, ∑ i, r i * v (π i) = 0

end PrimeObstruction.Series
