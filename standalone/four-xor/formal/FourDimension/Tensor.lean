module

public import FourDimension.Necessary
public import FourSupport.Block

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


open FourSupport Module.End

variable {X G : Type*} [Fintype X] [DecidableEq X] [AddCommGroup G] [Finite G]
  {D : Diagonal G} {s : G × G → Angle} {B : Pairing G}
  {A : I → G → Operator X} {ψ : Space (I → X)}

lemma local_space (hr : Represents D B s)
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hp : ψ ≠ 0) (hw : Wins D s A ψ) (i : I)
    {S : Submodule ℂ (Space (I → X))} (hm : ψ ∈ S)
    (hs : ∀ x, ∀ u ∈ S, atPlayer i (A i x) u ∈ S) :
    least D B ≤ Module.finrank ℂ S := by
  apply necessary (fun j x => atPlayer j (A j x))
    (fun j x => at_involutive j (hA j x).2)
    (fun _ _ h _ _ => at_commute h _ _) hr hp _ i hm hs
  intro z
  exact (at_product (fun j => A j (D.questions j z)) ψ).trans (hw z)

/-- Every finite register realizing the perfect sign needs at least
the square root of the minimum image order. -/
theorem local_dimension (hr : Represents D B s)
    (hp : PerfectFor X D.questions fun x => cis (s x)) :
    least D B ≤ Fintype.card X ^ 2 := by
  obtain ⟨_, A, ψ, hn, hA, hw⟩ := hp
  have hψ : ψ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  exact (local_space hr hA hψ (fun z => (hw z).1) 0 (mem_orbit 0 ψ)
    (fun x _ hu => orbit_stable _ _ _ hu)).trans (orbit_dim 0 ψ)

/-- Multiplicity bound for each positive eigenvalue of each reduced state. -/
theorem multiplicity (hr : Represents D B s)
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hw : Wins D s A ψ) (i : I) {r : ℝ} (hpos : 0 < r)
    (he : HasEigenvalue (reduced i ψ) (r : ℂ)) :
    least D B ≤ Module.finrank ℂ (eigenspace (reduced i ψ) (r : ℂ)) ^ 2 := by
  obtain ⟨φ, S, hn, hw', hm, hstable, hdim⟩ := block A ψ hA hw i r hpos he
  exact (local_space hr hA hn hw' i hm hstable).trans hdim

end FourDimension
