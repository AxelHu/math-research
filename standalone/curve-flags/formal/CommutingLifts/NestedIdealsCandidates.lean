module

public import CommutingLifts.NestedIdealsInduction

/-!
# Turning a relation of monomial columns into a legal polynomial

The data here index the individual candidates of (4.1). All
bidegrees can be treated together. Finiteness is required only of
the support of the proposed relation.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

namespace Stage

variable {J W : Type*} {B : Stage ι R J W}

/-- A shift δ, an old position j, a power s of the selected y and
a monomial in the original y variables. -/
@[ext]
structure Candidate (B : Stage ι R J W) where
  group : ℕ × J
  power : ℕ
  mon : ι →₀ ℕ
  bound : power ≤ (B.Z group.2).card
  keep : power = (B.Z group.2).card → ¬ ∀ i ∈ B.T group.2, 0 < mon i

/-- The additional y-polynomial of one term, with its scalar coefficient. -/
def encode (c : B.Candidate) (r : R) : Column ι R :=
  Polynomial.monomial c.power (monomial c.mon r)

/-- Group by the shift and the old position. -/
def collect (S : Finset B.Candidate) (r : B.Candidate → R) (p : ℕ × J) : Column ι R :=
  ∑ c ∈ S with c.group = p, encode c (r c)

theorem collect_legal (S : Finset B.Candidate) (r : B.Candidate → R) (p : ℕ × J) :
    Legal (B.Z p.2) (B.T p.2) (collect S r p) := by
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro s hs
    rw [collect,Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun c hc => ?_
    have h := c.bound
    rw [(mem_filter.mp hc).2] at h
    rw [encode,Polynomial.coeff_monomial_apply,ite_eq_right (ne_of_gt (h.trans_lt hs))]
  · intro d hd hdT
    apply mem_support_iff.mp hd
    rw [collect,Polynomial.finsetSum_coeff,coeff_sum]
    refine sum_eq_zero fun c hc => ?_
    have he := (mem_filter.mp hc).2
    rw [encode,Polynomial.coeff_monomial_apply]
    split_ifs with hs
    · rw [coeff_monomial,ite_eq_right]
      intro h
      have hk := c.keep
      rw [he] at hk
      exact hk hs.symm (h ▸ hdT)
    · rfl

theorem recover (S : Finset B.Candidate) (r : B.Candidate → R)
    {c : B.Candidate} (hc : c ∈ S) :
    ((collect S r c.group).coeff c.power).coeff c.mon = r c := by
  rw [collect,Polynomial.finsetSum_coeff,coeff_sum,
    sum_eq_single_of_mem c (show c ∈ S.filter (fun x => x.group = c.group) from
      mem_filter.mpr ⟨hc,rfl⟩)]
  · rw [encode,Polynomial.coeff_monomial_apply,ite_eq_left rfl,
      coeff_monomial,ite_eq_left rfl]
  · intro d hd hne
    rw [encode,Polynomial.coeff_monomial_apply]
    split_ifs with hs
    · rw [coeff_monomial,ite_eq_right]
      intro hm
      exact hne (Candidate.ext (mem_filter.mp hd).2 hs.symm hm.symm)
    · rfl

end Stage
end
end CommutingLifts.NestedIdeals
