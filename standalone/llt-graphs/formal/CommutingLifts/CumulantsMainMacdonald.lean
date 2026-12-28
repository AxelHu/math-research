module
public import CommutingLifts.CumulantsRelabel
public import CommutingLifts.CumulantsTranspose

/-!
# Macdonald cumulants on actual componentwise sums of ordinary partitions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Input
open Finset Restrictions ColorTable
open scoped Classical
variable {s H n : ℕ}

open Ribbon Alternant Polynomial
attribute [local instance] ChainWeight.partType

/-- HHL definition on one partition, with the columns in the
canonical order computed solely from that partition. -/
def HHL (r : Fin H → ℕ) (n : ℕ) :=
  modified (conjugate r) n

namespace Rows
variable (A : Rows s H) (π : Part s) (j : Quotient π)

def blockRow : Fin H → ℕ := A.partialRow (fun c => Quotient.mk π c = j)

theorem blockRow_decreasing : Antitone (A.blockRow π j) := by
  intro i k e
  unfold blockRow partialRow
  refine sum_le_sum fun c _ => ?_
  split
  · exact A.decreasing c e
  · exact le_rfl

theorem rows_add (i : Fin H) :
    A.blockRow π j i = ∑ t, if i.val < sublist A.color π A.height j t then 1 else 0 := by
  unfold blockRow
  rw [← A.componentwise]
  let p := kept A.color π j
  change (∑ t : A.Column, if p t
    then (if i.val < A.height t then 1 else 0) else 0) = _
  rw [← sum_filter]
  exact sum_subtype (p := p) (univ.filter p) (fun x => by simp)
    (fun x => if i.val < A.height x then 1 else 0)

theorem ordinary (n : ℕ) :
    HHL (A.blockRow π j) n = modified (sublist A.color π A.height j) n := by
  let h := sublist A.color π A.height j
  have hs : Antitone h := fun _ _ he => A.sorted he
  obtain ⟨e,he⟩ := sorted_iso h _ (A.rows_add π j)
    (fun t => A.exists_row t.val) (fun t => A.height_le t.val) hs
  rw [HHL,he]
  exact modified_rename e h n

def raw (n : ℕ) : MvPolynomial (Fin n) QT :=
  ∑ ρ : Part s, Series.mu ρ • ∏ b : Quotient ρ, HHL (A.blockRow ρ b) n

theorem raw_eq (n : ℕ) : A.raw n = numerator A.color A.height n := by
  simp only [raw,ordinary,numerator]

/-- Schur positivity for the cumulant on componentwise sums of
ordinary input partitions. The target shape a may be padded by
zeros up to the size of any finite alphabet. -/
theorem Macdonald {a : Fin n → ℕ} (ha : Antitone a) :
    ∃ Q : Polynomial ℕ[X],
      C ((X-1)^s : ℤ[X]) * liftQT Q = schurCoeff a (A.raw n) := by
  rw [raw_eq]
  exact macdonald_product A.color A.height ha

end Rows
end Input

end Cumulants

end
end CommutingLifts
