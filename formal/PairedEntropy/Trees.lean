import PairedEntropy.Plan
import PairedEntropy.Pair
import PairedEntropy.Rare
import PairedEntropy.Endpoint

/-! Entropy increments on the paired spatial tree and the angular blocks. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] {J l m : ℕ}
  (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

/-- b is the natural logarithm of the subdivision factor B in this library. -/
def bounded (f : ℕ → Ω → I) (length : ℕ) (D : ℝ) :=
  ∀ j < length, branching (f j) (f (j+1)) D

theorem branches {D : ℝ} (hf : Fanout T.cell J (exp D)) : bounded T.cell J D :=
  fun j hj x => hf j hj (T.cell j x)

def wrong (noise : Ω → Prop) (p : ℝ) (i : ℕ) (x : Ω) :=
  p/2 ≤ T.μ.conditional (T.cell i) (fun y => mark (noise y)) x

def chargeX (ν : Law Ω) (f : ℕ → Ω → I) (i : ℕ) := increase ν (f i) (f (i+1))
def chargeY (ν : Law Ω) (y : ℕ → ℕ → Ω → K) (v : ℕ × ℕ) :=
  increase ν (y v.1 v.2) (y v.1 (v.2+1))

def HX (ν : Law Ω) (f : ℕ → Ω → I) :=
  ∑ v ∈ visits l m, chargeX ν f (A.atStep v)

def HY (ν : Law Ω) (y : ℕ → ℕ → Ω → K) (l m : ℕ) :=
  ∑ v ∈ visits l m, chargeY ν y v

structure Angular (y : ℕ → ℕ → Ω → K) (l m : ℕ) (D : ℝ) : Prop where
  nested : ∀ i < l, Nested (y i) m
  fanout : ∀ i < l, bounded (y i) m D

/-- For stability threshold ε and original heavy threshold p. Only a
pointwise product of child counts is given. No entropies are assumed. -/
def Polar (hd : 0 < T.delta) (noise : Ω → Prop) (ε p C : ℝ) :=
  ∀ v ∈ visits l m,
    let j := A.atStep v
    reciprocal (T.law hd) T.μ (T.cell j) (T.cell (j+1))
      (Y v.1 v.2) (Y v.1 (v.2+1)) (light T.μ T.cell p j) (T.unstable ε j) (wrong T noise p j) C

omit [Fintype K] in
theorem sum_angles (ν : Law Ω) (l m : ℕ) :
    HY ν Y l m = ∑ i ∈ range l, increase ν (Y i 0) (Y i m) := by
  rw [HY,visits,sum_product]
  exact sum_congr rfl fun i _ => increase_sum ν (Y i) m

theorem sum_spatial (ν : Law Ω) {D : ℝ} (hd : 0 ≤ D) (hf : Fanout T.cell J (exp D)) :
    increase ν (T.cell 0) (T.cell J) - ((J:ℝ)-↑(l*m:ℕ))*D ≤ HX A ν T.cell := by
  rw [← increase_sum ν T.cell J]
  exact A.skipped (chargeX ν T.cell) (fun i hi =>
    increase_capacity ν hd (T.nested _ _ (Nat.le_succ i) hi) (branches T hf i hi))

end PairedEntropy
