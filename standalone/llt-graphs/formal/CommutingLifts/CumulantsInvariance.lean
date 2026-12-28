module
public import CommutingLifts.CumulantsSymmetric
public import CommutingLifts.CumulantsMainMacdonald
public import CommutingLifts.CumulantsMainLLT

/-!
# Both raw products are symmetric in the alphabet variables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Equiv Stock Blocks Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ}

namespace Setting
variable {g} (D : g.Setting s)

theorem permute (σ : Perm (Fin n)) (u : V → Fin n) :
    D.alternating (σ ∘ u) = D.alternating u := by
  obtain ⟨N,hn⟩ := D.bounded ℚ
  have hy : young (σ ∘ u) = young u := by
    apply Subgroup.ext
    intro τ
    exact ⟨fun h i => σ.injective (h i),fun h i => congrArg σ (h i)⟩
  rw [← D.polynomial_formula hn,← D.polynomial_formula hn]
  unfold frobPoly
  rw [hy]

theorem symmetric (n : ℕ) : Alternant.Symmetric (D.rawLLT n) := by
  rw [raw_eq]
  apply Alternant.symmetric
  intro σ u
  rw [collect_eq,collect_eq,permute]

end Setting
end Grid

namespace Ribbon
open Equiv ColorTable Restrictions Alternant
open scoped Classical
variable {T : Type*} [LinearOrder T] [Fintype T] {h : T → ℕ} {s n : ℕ}
    (c : T → Clr s)

theorem permute (k : ℕ) (σ : Perm (Fin n)) (u : Box h → Fin n) :
    macdonald c (σ ∘ u) k = macdonald c u k := by
  rw [by_major,by_major]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · exact (m.setup c).permute σ u
  · rfl

theorem symmetric (h : T → ℕ) (n : ℕ) :
    Alternant.Symmetric (numerator c h n) := by
  rw [numerator_eq]
  apply Alternant.symmetric
  intro σ u
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  exact (full_coeff c k (σ ∘ u)).trans ((permute c k σ u).trans (full_coeff c k u).symm)

end Ribbon

namespace Input.Rows
variable {s H : ℕ}

theorem symmetric (A : Rows s H) (n : ℕ) :
    Alternant.Symmetric (A.raw n) := by rw [raw_eq]; exact Ribbon.symmetric _ _ _

end Input.Rows

end Cumulants

end
end CommutingLifts
