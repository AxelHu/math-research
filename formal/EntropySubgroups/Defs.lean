import EntropyIncrements.Embedding.RealSignal

/-!
# Entropy of a sum and distance to a uniform subgroup

All inputs below may have repeated labels. Independence uses the product
of the two labeling laws. The group is additive throughout.
-/

noncomputable section
open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

variable {Ω Ξ G : Type*} [Fintype Ω] [Fintype Ξ] [AddCommGroup G]

def gain (w : Ω → ℝ) (v : Ξ → ℝ) (Y : Ω → G) (W : Ξ → G) :=
  discreteEntropy (fun a : Ω × Ξ => w a.1 * v a.2) (fun a => Y a.1 + W a.2) -
    discreteEntropy v W

def doubling (w : Ω → ℝ) (Y : Ω → G) := gain w w Y Y

def subgroupGap (w : Ω → ℝ) (Y : Ω → G) (V : AddSubgroup G) :=
  discreteEntropy w (fun i => QuotientAddGroup.mk' V (Y i)) +
    (log (Nat.card V) - discreteEntropy w Y) / 2

/-- Every finite subgroup is at entropy distance at least d. -/
def Separated (w : Ω → ℝ) (Y : Ω → G) (d : ℝ) : Prop :=
  ∀ V : AddSubgroup G, Finite V → d ≤ subgroupGap w Y V

end EntropySubgroups
