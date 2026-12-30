module
public import CommutingLifts.FusionCartierProducts

/-!
# A finite Laurent window with integral weights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K ι I κ M : Type*} [Field K] [Fintype I] [Fintype ι] [LinearOrder ι]
    [AddCommMonoid M]

/-- The exact coefficient of the scaled exponent. The chart may have negative
exponents; no positivity hypothesis enters the extraction. -/
def hit (I : Type*) [Fintype I] (e : ι → M) (x : ι) (u : I → ι) : Prop :=
  ∑ t, e (u t) = Fintype.card I • e x

variable (e : ι → M)

omit [Fintype ι] [LinearOrder ι] in
theorem hit_constant (x : ι) : hit I e x (fun _ => x) := by
  simp [hit]

omit [Fintype ι] [LinearOrder ι] in
theorem hit_weight (phi : M →+ ℤ) :
    PreservesWeight (hit I e) (phi ∘ e) := by
  intro x u h
  unfold hit at h
  replace h := congrArg phi h
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h
  exact h

/-- A normalized vector with each possible leading column, simultaneously
minimizing all listed support functions. -/
theorem laurent_basis {S : Submodule K (ι → K)} (t : I)
    (hs : Stable S (hit I e)) (l : M →+ ℤ) (hl : StrictMono (l ∘ e))
    (w : κ → M →+ ℤ) (hd : ∀ k i j, w k (e i) - w k (e j) < (Fintype.card I : ℤ)) :
    let W := fun k => w k ∘ e
    ∃ v : Tags S → ι → K, LinearIndependent K v ∧ Submodule.span K (Set.range v) = S ∧
      (∀ a, Best S W a.val (v a)) ∧
      ∀ s b, Submodule.span K (v '' {a | v a ∈ cut S W s b}) = cut S W s b :=
  basis_of_extraction t hs (hit_constant e) hl (hit_weight e l)
    (fun k => hit_weight e (w k)) hd

end FusionCartier

end
end CommutingLifts
