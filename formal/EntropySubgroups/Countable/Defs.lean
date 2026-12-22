import EntropySubgroups.Defs
import EntropyIncrements.Coordinate
import EntropyIncrements.Countable.IID

/-! Countable laws, including the entropy distances of their quotient laws. -/

noncomputable section
open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

variable {Ω G : Type*} [AddCommGroup G]

def countableDoubling (w : Ω → ℝ) (Y : Ω → G) :=
  countableEntropy (fun a : Ω × Ω => w a.1 * w a.2) (fun a => Y a.1 + Y a.2) -
    countableEntropy w Y

def countableGap (w : Ω → ℝ) (Y : Ω → G) (V : AddSubgroup G) :=
  countableEntropy w (fun i => QuotientAddGroup.mk' V (Y i)) +
    (log (Nat.card V) - countableEntropy w Y) / 2

def Away (w : Ω → ℝ) (Y : Ω → G) (d : ℝ) : Prop :=
  ∀ V : AddSubgroup G, Finite V → d ≤ countableGap w Y V

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}

def deficit (w : ∀ i, A i → ℝ) (X : ∀ i, A i → G) (s : Finset I) :=
  subsetEntropy w X univ - subsetEntropy w X s

end EntropySubgroups
